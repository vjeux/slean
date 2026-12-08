//! Port of Lake's `Lake.Util.Name` (`src/lake/Lake/Util/Name.lean`): name helpers, the empty
//! name maps, and `Name.quoteFrom`.
//!
//! Lake code is not under a heartbeat budget.

use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::ObjOnce;
use slean_rt::lean::*;

const MODULE: &str = "Lake.Util.Name";

type Obj = *mut lean_object;
type F1 = unsafe extern "C" fn(Obj) -> Obj;

unsafe extern "C" {
    fn l_String_toName(s: Obj) -> Obj;
    fn l_Lean_Name_str___override(p: Obj, s: Obj) -> Obj;
    fn l_Lean_Name_num___override(p: Obj, v: Obj) -> Obj;
    fn l_Lean_Syntax_setHeadInfo(stx: Obj, info: Obj) -> Obj;
    fn l_Lean_SourceInfo_fromRef(r: Obj, canonical: u8) -> Obj;
    fn l_Lean_Syntax_copyHeadTailInfoFrom(stx: Obj, src: Obj) -> Obj;
    fn l_Lean_Syntax_mkNameLit(val: Obj, info: Obj) -> Obj;
    fn l_Lean_quoteNameMk(n: Obj) -> Obj;
    fn l_String_intercalate(sep: Obj, l: Obj) -> Obj;
    fn l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(acc: Obj, n: Obj) -> Obj;
    fn l_Lake_RBArray_empty___redArg() -> Obj;
}

unsafe fn mk_str(s: &str) -> Obj {
    unsafe { lean_mk_string_from_bytes(s.as_ptr().cast(), s.len()) }
}

/// `stringToLegalOrSimpleName (s : String) : Name`: `s.toName`, or `Name.mkSimple s` when that
/// is anonymous.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_stringToLegalOrSimpleName(s: Obj) -> Obj {
    const SYM: &str = "l_Lake_stringToLegalOrSimpleName";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(SYM)(s) };
    }
    port::object(
        MODULE,
        "Lake.stringToLegalOrSimpleName",
        Shape::Full,
        &[s],
        || unsafe {
            lean_inc(s);
            let n = l_String_toName(s);
            if !lean_is_scalar(n) {
                lean_dec(s);
                return n;
            }
            l_Lean_Name_str___override(lean_box(0), s)
        },
        || unsafe { port::original::<F1>(SYM)(s) },
    )
}

/// `Name.eraseHead`: the name without its first component.
unsafe fn erase_head(n: Obj) -> Obj {
    unsafe {
        if lean_is_scalar(n) {
            return n;
        }
        let p = lean_ctor_get(n, 0);
        if lean_is_scalar(p) {
            lean_dec(n);
            return lean_box(0);
        }
        let v = lean_ctor_get(n, 1);
        lean_inc(p);
        lean_inc(v);
        let num = lean_obj_tag(n) == 2;
        lean_dec(n);
        let p = erase_head(p);
        if num {
            l_Lean_Name_num___override(p, v)
        } else {
            l_Lean_Name_str___override(p, v)
        }
    }
}

/// # Safety
/// Called by Lean with an owned name.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Name_eraseHead(n: Obj) -> Obj {
    const SYM: &str = "l_Lake_Name_eraseHead";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(SYM)(n) };
    }
    port::object(
        MODULE,
        "Lake.Name.eraseHead",
        Shape::Full,
        &[n],
        || unsafe { erase_head(n) },
        || unsafe { port::original::<F1>(SYM)(n) },
    )
}

/// `Name.quoteFrom (ref : Syntax) (n : Name) (canonical := false) : Term`: `quote n`, with the
/// head and tail info of `ref` (whose head info is made from `ref` with `canonical`).
unsafe fn quote_from(r: Obj, n: Obj, canonical: u8) -> Obj {
    unsafe {
        let info = l_Lean_SourceInfo_fromRef(r, canonical);
        let r = l_Lean_Syntax_setHeadInfo(r, info);
        // `quote n` (Init/Meta/Defs.lean's `Quote Name`): a name literal when every part can be
        // escaped, else `quoteNameMk n`.
        lean_inc(n);
        let parts = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_box(0), n);
        let q = if lean_is_scalar(parts) {
            l_Lean_quoteNameMk(n)
        } else {
            lean_dec(n);
            let ss = lean_ctor_get(parts, 0);
            lean_inc(ss);
            lean_dec(parts);
            let dot = mk_str(".");
            let joined = l_String_intercalate(dot, ss);
            lean_dec(dot);
            let mut lit = b"`".to_vec();
            lit.extend_from_slice(std::slice::from_raw_parts(
                lean_string_cstr(joined),
                lean_string_size(joined) - 1,
            ));
            lean_dec(joined);
            let lit = l_Lean_Syntax_mkNameLit(
                lean_mk_string_from_bytes(lit.as_ptr().cast(), lit.len()),
                lean_box(2), // SourceInfo.none
            );
            let args = lean_mk_empty_array_with_capacity(lean_box(1));
            let args = lean_array_push(args, lit);
            let kind = ["Lean", "Parser", "Term", "quotedName"]
                .iter()
                .fold(lean_box(0), |p, c| l_Lean_Name_str___override(p, mk_str(c)));
            let node = lean_alloc_ctor(1, 3, 0);
            lean_ctor_set(node, 0, lean_box(2));
            lean_ctor_set(node, 1, kind);
            lean_ctor_set(node, 2, args);
            node
        };
        let stx = l_Lean_Syntax_copyHeadTailInfoFrom(q, r);
        lean_dec(r);
        stx
    }
}

/// # Safety
/// Called by Lean with an owned syntax and name.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Name_quoteFrom(r: Obj, n: Obj, canonical: u8) -> Obj {
    type F = unsafe extern "C" fn(Obj, Obj, u8) -> Obj;
    const SYM: &str = "l_Lake_Name_quoteFrom";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(r, n, canonical) };
    }
    port::object(
        MODULE,
        "Lake.Name.quoteFrom",
        Shape::Full,
        &[r, n],
        || unsafe { quote_from(r, n, canonical) },
        || unsafe { port::original::<F>(SYM)(r, n, canonical) },
    )
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Name_quoteFrom___boxed(r: Obj, n: Obj, canonical: Obj) -> Obj {
    unsafe { l_Lake_Name_quoteFrom(r, n, lean_unbox(canonical) as u8) }
}

// ---- The empty maps ------------------------------------------------------------------------------

/// `NameMap.empty`, `DNameMap.empty`: the empty tree (`leaf`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_NameMap_empty___redArg() -> Obj {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_NameMap_empty___redArg___boxed(_u: Obj) -> Obj {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_NameMap_empty(_a: Obj) -> Obj {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_DNameMap_empty___redArg() -> Obj {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_DNameMap_empty___redArg___boxed(_u: Obj) -> Obj {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_DNameMap_empty(_a: Obj) -> Obj {
    lean_box(1)
}

/// `OrdNameMap.empty`, `mkOrdNameMap`: `RBArray.empty`, built once and shared.
static ORD_EMPTY: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn mk_ord_empty() -> Obj {
    unsafe { l_Lake_RBArray_empty___redArg() }
}

unsafe fn ord_empty() -> Obj {
    ORD_EMPTY.get(mk_ord_empty)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_OrdNameMap_empty___redArg() -> Obj {
    unsafe { ord_empty() }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_OrdNameMap_empty___redArg___boxed(_u: Obj) -> Obj {
    unsafe { ord_empty() }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_OrdNameMap_empty(_a: Obj) -> Obj {
    unsafe { ord_empty() }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mkOrdNameMap___redArg() -> Obj {
    unsafe { ord_empty() }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mkOrdNameMap___redArg___boxed(_u: Obj) -> Obj {
    unsafe { ord_empty() }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mkOrdNameMap(_a: Obj) -> Obj {
    unsafe { ord_empty() }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Util_Name, meta_initialize_Lake_Util_Name, initialize_Lake_Util_Name;
    imports: [
        Lean_Data_Json: runtime_initialize_Lean_Data_Json, initialize_Lean_Data_Json,
        Lake_Util_RBArray: runtime_initialize_Lake_Util_RBArray, initialize_Lake_Util_RBArray,
        Init_Data_Ord_UInt: runtime_initialize_Init_Data_Ord_UInt, initialize_Init_Data_Ord_UInt,
        Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude,
        Lean_Data_Name: runtime_initialize_Lean_Data_Name, initialize_Lean_Data_Name,
    ];
    globals: [];
    aliases: [];
    runtime: |_| {
        port::without_heartbeat_budget(MODULE);
        None
    };
    meta: |_| None;
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lake_stringToLegalOrSimpleName as *const (),
        l_Lake_Name_eraseHead as *const (),
        l_Lake_Name_quoteFrom as *const (),
        l_Lake_Name_quoteFrom___boxed as *const (),
        l_Lake_NameMap_empty___redArg as *const (),
        l_Lake_NameMap_empty___redArg___boxed as *const (),
        l_Lake_NameMap_empty as *const (),
        l_Lake_DNameMap_empty___redArg as *const (),
        l_Lake_DNameMap_empty___redArg___boxed as *const (),
        l_Lake_DNameMap_empty as *const (),
        l_Lake_OrdNameMap_empty___redArg as *const (),
        l_Lake_OrdNameMap_empty___redArg___boxed as *const (),
        l_Lake_OrdNameMap_empty as *const (),
        l_Lake_mkOrdNameMap___redArg as *const (),
        l_Lake_mkOrdNameMap___redArg___boxed as *const (),
        l_Lake_mkOrdNameMap as *const (),
        runtime_initialize_Lake_Util_Name as *const (),
        meta_initialize_Lake_Util_Name as *const (),
        initialize_Lake_Util_Name as *const (),
    ]
}
