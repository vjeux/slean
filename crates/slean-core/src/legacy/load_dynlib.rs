//! Port of Lean v4.36.0's `src/Lean/LoadDynlib.lean` (Copyright Mac Malone, Apache 2.0): loading
//! shared libraries and plugins (`lean_load_dynlib`, `lean_load_plugin`). The reference counting,
//! including where the compiled code reuses an exclusive IO result or string slice in place, is
//! the generated C's.

unsafe extern "C-unwind" {
    // slean-frontend's ports of Lean's C++ (`src/runtime/...`), and `IO.userError`'s export.
    fn lean_dynlib_get(dynlib: *mut lean_object, name: *mut lean_object) -> *mut lean_object;
    fn lean_dynlib_load(path: *mut lean_object) -> *mut lean_object;
    fn lean_dynlib_symbol_run_as_init(
        dynlib: *mut lean_object,
        sym: *mut lean_object,
    ) -> *mut lean_object;
    fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object;
}
use slean_leanobj::port;
use slean_leanobj::statics::StaticString;
use slean_rt::lean::*;

const MODULE: &str = "Lean.LoadDynlib";

unsafe extern "C" {
    // `Init` (stays Lean).
    fn l_System_FilePath_fileStem(p: *mut lean_object) -> *mut lean_object;
    fn l_String_Slice_pos_x21(s: *mut lean_object, off: *mut lean_object) -> *mut lean_object;
    fn l_String_Slice_toString(s: *mut lean_object) -> *mut lean_object;
}

/// `DynlibImpl` (private opaque, `NonemptyType`): erased.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_LoadDynlib_0__Lean_DynlibImpl: *mut lean_object =
    std::ptr::null_mut();

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg()
-> *mut lean_object {
    lean_box(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg___boxed(
    _dummy: *mut lean_object,
) -> *mut lean_object {
    lean_box(0)
}

/// `Dynlib.SymbolImpl (dynlib)`: `dynlib` borrowed; erased.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl(
    _dynlib: *mut lean_object,
) -> *mut lean_object {
    lean_box(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___boxed(
    dynlib: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_dec(dynlib) };
    lean_box(0)
}

// The boxed entry points of the `@[extern]` declarations.

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Dynlib_load___boxed(
    path: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = lean_dynlib_load(path);
        lean_dec_ref(path);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Dynlib_get_x3f___boxed(
    dynlib: *mut lean_object,
    sym: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = lean_dynlib_get(dynlib, sym);
        lean_dec_ref(sym);
        lean_dec(dynlib);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Dynlib_Symbol_runAsInit___boxed(
    dynlib: *mut lean_object,
    sym: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = lean_dynlib_symbol_run_as_init(dynlib, sym);
        lean_dec(sym);
        lean_dec(dynlib);
        r
    }
}

// The `unsafe` blocks of `loadDynlib` and `loadPlugin`, compiled as auxiliary definitions.

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_loadDynlib_unsafe__1(
    dynlib: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_runtime_mark_persistent(dynlib) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_loadDynlib_unsafe__1___boxed(
    dynlib: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_runtime_mark_persistent(dynlib) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__4(
    dynlib: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_runtime_mark_persistent(dynlib) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__4___boxed(
    dynlib: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_runtime_mark_persistent(dynlib) }
}

/// Both borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__7(
    dynlib: *mut lean_object,
    sym: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_dynlib_symbol_run_as_init(dynlib, sym) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__7___boxed(
    dynlib: *mut lean_object,
    sym: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = lean_dynlib_symbol_run_as_init(dynlib, sym);
        lean_dec(sym);
        lean_dec(dynlib);
        r
    }
}

/// An IO result's tag and field, with the result itself when it was exclusive (its memory is
/// then reused, its field taken) or `None` after the field was taken and the result released.
unsafe fn reset_io(r: *mut lean_object) -> (u32, *mut lean_object, Option<*mut lean_object>) {
    unsafe {
        let tag = lean_obj_tag(r);
        let a = lean_ctor_get(r, 0);
        if lean_is_exclusive(r) {
            (tag, a, Some(r))
        } else {
            lean_inc(a);
            lean_dec(r);
            (tag, a, None)
        }
    }
}

/// A one-field IO result with tag `tag`, in `reuse` when there is one.
unsafe fn io_result(
    reuse: Option<*mut lean_object>,
    tag: u8,
    v: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        match reuse {
            Some(r) => {
                lean_ctor_set_tag(r, tag);
                lean_ctor_set(r, 0, v);
                r
            }
            None => {
                let r = lean_alloc_ctor(tag as u32, 1, 0);
                lean_ctor_set(r, 0, v);
                r
            }
        }
    }
}

/// `loadDynlib (path : FilePath) : IO Unit`: `path` owned.
fn load_dynlib(path: *mut lean_object) -> *mut lean_object {
    unsafe {
        let r = lean_dynlib_load(path);
        lean_dec_ref(path);
        let (tag, a, reuse) = reset_io(r);
        if tag == 0 {
            let u = lean_runtime_mark_persistent(a);
            lean_dec(u);
            io_result(reuse, 0, lean_box(0))
        } else {
            match reuse {
                Some(r) => r,
                None => io_result(None, 1, a),
            }
        }
    }
}

type FnObj1 = unsafe extern "C" fn(*mut lean_object) -> *mut lean_object;
type FnObj2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;

/// `@[export lean_load_dynlib] loadDynlib`. Not cross-checked: loading twice is not idempotent
/// for the caller (the library is marked persistent).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_load_dynlib(path: *mut lean_object) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>("lean_load_dynlib")(path) };
    }
    load_dynlib(path)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_loadDynlib___boxed(
    path: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_load_dynlib(path) }
}

static SHARED: StaticString<8> = slean_leanobj::static_string!("_shared");
static LIB: StaticString<4> = slean_leanobj::static_string!("lib");
static NOT_FOUND: StaticString<46> =
    slean_leanobj::static_string!("error loading plugin, initializer not found '");
static QUOTE: StaticString<2> = slean_leanobj::static_string!("'");
static INITIALIZE: StaticString<12> = slean_leanobj::static_string!("initialize_");
static INVALID_NAME: StaticString<38> =
    slean_leanobj::static_string!("error, plugin has invalid file name '");

/// `String.Slice.dropSuffix "_shared"` on a slice `⟨str, start, stop⟩` (owned), reusing it
/// when exclusive.
fn drop_shared_suffix(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        let str = lean_ctor_get(s, 0);
        let start = lean_ctor_get(s, 1);
        let stop = lean_ctor_get(s, 2);
        let n = lean_unsigned_to_nat(7);
        let len = lean_nat_sub(stop, start);
        if lean_nat_dec_le(n, len) == 0 {
            lean_dec(len);
            return s;
        }
        let off = lean_nat_sub(len, n);
        lean_dec(len);
        let at = lean_nat_add(start, off);
        let matches = lean_string_memcmp(str, SHARED.get(), at, lean_unsigned_to_nat(0), n);
        lean_dec(at);
        if matches == 0 {
            lean_dec(off);
            return s;
        }
        lean_inc(start);
        lean_inc_ref(str);
        let p = l_String_Slice_pos_x21(s, off);
        lean_dec(off);
        let reuse = if lean_is_exclusive(s) {
            lean_dec(lean_ctor_get(s, 2));
            lean_dec(lean_ctor_get(s, 1));
            lean_dec(lean_ctor_get(s, 0));
            Some(s)
        } else {
            lean_dec(s);
            None
        };
        let new_stop = lean_nat_add(start, p);
        lean_dec(p);
        match reuse {
            Some(r) => {
                lean_ctor_set(r, 2, new_stop);
                r
            }
            None => {
                let r = lean_alloc_ctor(0, 3, 0);
                lean_ctor_set(r, 0, str);
                lean_ctor_set(r, 1, start);
                lean_ctor_set(r, 2, new_stop);
                r
            }
        }
    }
}

/// `String.dropPrefix s "lib"` (`s` owned): the slice of `s` after the prefix.
fn drop_lib_prefix(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        let size = lean_string_utf8_byte_size(s);
        let slice = lean_alloc_ctor(0, 3, 0);
        lean_ctor_set(slice, 0, s);
        lean_ctor_set(slice, 1, lean_unsigned_to_nat(0));
        lean_ctor_set(slice, 2, size);
        let s = slice;
        let str = lean_ctor_get(s, 0);
        let start = lean_ctor_get(s, 1);
        let stop = lean_ctor_get(s, 2);
        let n = lean_unsigned_to_nat(3);
        let len = lean_nat_sub(stop, start);
        let long_enough = lean_nat_dec_le(n, len);
        lean_dec(len);
        if long_enough == 0 {
            return s;
        }
        if lean_string_memcmp(str, LIB.get(), start, lean_unsigned_to_nat(0), n) == 0 {
            return s;
        }
        lean_inc(stop);
        lean_inc(start);
        lean_inc_ref(str);
        let p = l_String_Slice_pos_x21(s, n);
        let reuse = if lean_is_exclusive(s) {
            lean_dec(lean_ctor_get(s, 2));
            lean_dec(lean_ctor_get(s, 1));
            lean_dec(lean_ctor_get(s, 0));
            Some(s)
        } else {
            lean_dec(s);
            None
        };
        let new_start = lean_nat_add(start, p);
        lean_dec(p);
        lean_dec(start);
        match reuse {
            Some(r) => {
                lean_ctor_set(r, 1, new_start);
                r
            }
            None => {
                let r = lean_alloc_ctor(0, 3, 0);
                lean_ctor_set(r, 0, str);
                lean_ctor_set(r, 1, new_start);
                lean_ctor_set(r, 2, stop);
                r
            }
        }
    }
}

/// `loadPlugin (path : FilePath) (initFn? : Option String) : IO Unit`: both owned.
fn load_plugin(path: *mut lean_object, init_fn: *mut lean_object) -> *mut lean_object {
    unsafe {
        let r = lean_io_realpath(path);
        let (tag, path, reuse) = reset_io(r);
        if tag != 0 {
            // The error result as it was (reused) or rebuilt.
            lean_dec(init_fn);
            return match reuse {
                Some(r) => r,
                None => io_result(None, 1, path),
            };
        }
        // The initializer's name.
        let name = if lean_obj_tag(init_fn) == 0 {
            lean_inc(path);
            let stem = l_System_FilePath_fileStem(path);
            if lean_obj_tag(stem) == 1 {
                if let Some(r) = reuse {
                    lean_free_object(r);
                }
                let v = lean_ctor_get(stem, 0);
                lean_inc(v);
                lean_dec_ref(stem);
                let slice = drop_shared_suffix(drop_lib_prefix(v));
                let base = l_String_Slice_toString(slice);
                lean_dec_ref(slice);
                let name = lean_string_append(INITIALIZE.get(), base);
                lean_dec_ref(base);
                name
            } else {
                lean_dec(stem);
                let msg = lean_string_append(INVALID_NAME.get(), path);
                lean_dec(path);
                let msg = lean_string_append(msg, QUOTE.get());
                return io_result(reuse, 1, lean_mk_io_user_error(msg));
            }
        } else {
            if let Some(r) = reuse {
                lean_free_object(r);
            }
            let v = lean_ctor_get(init_fn, 0);
            lean_inc(v);
            lean_dec_ref(init_fn);
            v
        };
        let r = lean_dynlib_load(path);
        lean_dec(path);
        let (tag, dynlib, reuse) = reset_io(r);
        if tag != 0 {
            lean_dec_ref(name);
            return match reuse {
                Some(r) => r,
                None => io_result(None, 1, dynlib),
            };
        }
        let sym = lean_dynlib_get(dynlib, name);
        if lean_obj_tag(sym) == 1 {
            if let Some(r) = reuse {
                lean_free_object(r);
            }
            lean_dec_ref(name);
            let s = lean_ctor_get(sym, 0);
            lean_inc(s);
            lean_dec_ref(sym);
            lean_inc(dynlib);
            let u = lean_runtime_mark_persistent(dynlib);
            lean_dec(u);
            let res = lean_dynlib_symbol_run_as_init(dynlib, s);
            lean_dec(s);
            lean_dec(dynlib);
            res
        } else {
            lean_dec(sym);
            lean_dec(dynlib);
            let msg = lean_string_append(NOT_FOUND.get(), name);
            lean_dec_ref(name);
            let msg = lean_string_append(msg, QUOTE.get());
            io_result(reuse, 1, lean_mk_io_user_error(msg))
        }
    }
}

/// `@[export lean_load_plugin] loadPlugin`. Not cross-checked: initializers run once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_load_plugin(
    path: *mut lean_object,
    init_fn: *mut lean_object,
) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>("lean_load_plugin")(path, init_fn) };
    }
    load_plugin(path, init_fn)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_loadPlugin___boxed(
    path: *mut lean_object,
    init_fn: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_load_plugin(path, init_fn) }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_LoadDynlib, meta_initialize_Lean_LoadDynlib, initialize_Lean_LoadDynlib;
    imports: [
        Init_System_IO: runtime_initialize_Init_System_IO, initialize_Init_System_IO,
        Init_Data_String_TakeDrop: runtime_initialize_Init_Data_String_TakeDrop, initialize_Init_Data_String_TakeDrop,
        Init_Data_ToString_Macro: runtime_initialize_Init_Data_ToString_Macro, initialize_Init_Data_ToString_Macro,
    ];
    globals: [l___private_Lean_LoadDynlib_0__Lean_DynlibImpl];
    aliases: [];
    runtime: |_| unsafe {
        l___private_Lean_LoadDynlib_0__Lean_DynlibImpl = lean_box(0);
        lean_mark_persistent(l___private_Lean_LoadDynlib_0__Lean_DynlibImpl);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> [*const (); 21] {
    [
        &raw const l___private_Lean_LoadDynlib_0__Lean_DynlibImpl as *const (),
        l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg as *const (),
        l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg___boxed as *const (),
        l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl as *const (),
        l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___boxed as *const (),
        l_Lean_Dynlib_load___boxed as *const (),
        l_Lean_Dynlib_get_x3f___boxed as *const (),
        l_Lean_Dynlib_Symbol_runAsInit___boxed as *const (),
        l___private_Lean_LoadDynlib_0__Lean_loadDynlib_unsafe__1 as *const (),
        l___private_Lean_LoadDynlib_0__Lean_loadDynlib_unsafe__1___boxed as *const (),
        l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__4 as *const (),
        l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__4___boxed as *const (),
        l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__7 as *const (),
        l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__7___boxed as *const (),
        lean_load_dynlib as *const (),
        l_Lean_loadDynlib___boxed as *const (),
        lean_load_plugin as *const (),
        l_Lean_loadPlugin___boxed as *const (),
        runtime_initialize_Lean_LoadDynlib as *const (),
        meta_initialize_Lean_LoadDynlib as *const (),
        initialize_Lean_LoadDynlib as *const (),
    ]
}
