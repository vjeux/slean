//! Port of Lean v4.36.0's `src/Lean/PrivateName.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): private names (`_private.<module>.0.<name>`). Every entry point keeps the compiled
//! module's C symbol, signature and reference counting (the generated C is the reference for
//! which arguments are borrowed), and cross-checks against the original under
//! `SLEAN_RUST_CHECK`.

use slean_leanobj::port;
use slean_leanobj::statics::{StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;

const MODULE: &str = "Lean.PrivateName";

/// `"_private"` and `` `_private `` (`Name.str .anonymous "_private"` with its cached hash), the
/// compiled module's closed terms.
static PRIVATE_STR: StaticString<9> = slean_leanobj::static_string!("_private");
static PRIVATE_HEADER: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [
        SyncPtr::boxed(0),
        SyncPtr(&PRIVATE_STR as *const StaticString<9> as *const lean_object),
    ],
    [103, 214, 75, 80, 34, 198, 193, 153],
);

/// `Lean.privateHeader`.
#[unsafe(no_mangle)]
pub static mut l_Lean_privateHeader: SyncPtr =
    SyncPtr(&PRIVATE_HEADER as *const StaticCtor<2, 8> as *const lean_object);

fn private_header() -> *mut lean_object {
    unsafe { l_Lean_privateHeader.get() }
}

unsafe extern "C" {
    // `Init` (stays Lean); arguments owned.
    fn l_Lean_Name_append(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Name_num___override(p: *mut lean_object, i: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Name_str___override(p: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
}

type FnObj2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
type FnObj1 = unsafe extern "C" fn(*mut lean_object) -> *mut lean_object;
type FnBool1 = unsafe extern "C" fn(*mut lean_object) -> u8;

/// `Lean.mkPrivateNameCore (mainModule n : Name) : Name`: both arguments owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkPrivateNameCore(
    main_module: *mut lean_object,
    n: *mut lean_object,
) -> *mut lean_object {
    let rust = || unsafe {
        let p = l_Lean_Name_append(private_header(), main_module);
        let p = l_Lean_Name_num___override(p, lean_unsigned_to_nat(0));
        l_Lean_Name_append(p, n)
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>("l_Lean_mkPrivateNameCore")(main_module, n) };
    }
    port::object(
        MODULE,
        "Lean.mkPrivateNameCore",
        slean_leanobj::crosscheck::Shape::Full,
        &[main_module, n],
        rust,
        || unsafe { port::original::<FnObj2>("l_Lean_mkPrivateNameCore")(main_module, n) },
    )
}

fn is_private_name(mut x: *mut lean_object) -> u8 {
    unsafe {
        loop {
            match lean_obj_tag(x) {
                0 => return 0,
                1 => {
                    if lean_name_eq(x, private_header()) != 0 {
                        return 1;
                    }
                    x = lean_ctor_get(x, 0);
                }
                _ => x = lean_ctor_get(x, 0),
            }
        }
    }
}

/// `Lean.isPrivateName : Name → Bool`: borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isPrivateName(x: *mut lean_object) -> u8 {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnBool1>("l_Lean_isPrivateName")(x) };
    }
    port::scalar(
        MODULE,
        "Lean.isPrivateName",
        &[],
        || is_private_name(x),
        || unsafe { port::original::<FnBool1>("l_Lean_isPrivateName")(x) },
    )
}

/// The boxed `Lean.isPrivateName`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isPrivateName___boxed(x: *mut lean_object) -> *mut lean_object {
    let r = unsafe { l_Lean_isPrivateName(x) };
    unsafe { lean_dec(x) };
    lean_box(r as usize)
}

fn is_private_prefix_go(mut n: *mut lean_object) -> u8 {
    unsafe {
        loop {
            if lean_name_eq(n, private_header()) != 0 {
                return 1;
            }
            if lean_obj_tag(n) != 1 {
                return 0;
            }
            n = lean_ctor_get(n, 0);
        }
    }
}

/// `Lean.isPrivatePrefix.go` (private): borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go(
    n: *mut lean_object,
) -> u8 {
    const SYM: &str = "l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnBool1>(SYM)(n) };
    }
    port::scalar(
        MODULE,
        "Lean.isPrivatePrefix.go",
        &[],
        || is_private_prefix_go(n),
        || unsafe { port::original::<FnBool1>(SYM)(n) },
    )
}

/// The boxed `Lean.isPrivatePrefix.go`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go___boxed(
    n: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go(n) };
    unsafe { lean_dec(n) };
    lean_box(r as usize)
}

fn is_private_prefix(n: *mut lean_object) -> u8 {
    unsafe {
        if lean_obj_tag(n) != 2 {
            return 0;
        }
        let pre = lean_ctor_get(n, 0);
        let i = lean_ctor_get(n, 1);
        if lean_nat_dec_eq(i, lean_unsigned_to_nat(0)) == 0 {
            return 0;
        }
        l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go(pre)
    }
}

/// `Lean.isPrivatePrefix : Name → Bool`: borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isPrivatePrefix(n: *mut lean_object) -> u8 {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnBool1>("l_Lean_isPrivatePrefix")(n) };
    }
    port::scalar(
        MODULE,
        "Lean.isPrivatePrefix",
        &[],
        || is_private_prefix(n),
        || unsafe { port::original::<FnBool1>("l_Lean_isPrivatePrefix")(n) },
    )
}

/// The boxed `Lean.isPrivatePrefix`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isPrivatePrefix___boxed(n: *mut lean_object) -> *mut lean_object {
    let r = unsafe { l_Lean_isPrivatePrefix(n) };
    unsafe { lean_dec(n) };
    lean_box(r as usize)
}

/// `Lean.privateToUserNameAux` (private): owned. Drops the `_private.<module>.0` prefix.
fn private_to_user_name_aux(n: *mut lean_object) -> *mut lean_object {
    unsafe {
        match lean_obj_tag(n) {
            0 => n,
            1 => {
                let pre = lean_ctor_get(n, 0);
                lean_inc(pre);
                let s = lean_ctor_get(n, 1);
                lean_inc_ref(s);
                lean_dec_ref(n);
                let p = l___private_Lean_PrivateName_0__Lean_privateToUserNameAux(pre);
                l_Lean_Name_str___override(p, s)
            }
            _ => {
                let pre = lean_ctor_get(n, 0);
                lean_inc(pre);
                let i = lean_ctor_get(n, 1);
                lean_inc(i);
                let private = l_Lean_isPrivatePrefix(n);
                lean_dec_ref(n);
                if private == 0 {
                    let p = l___private_Lean_PrivateName_0__Lean_privateToUserNameAux(pre);
                    l_Lean_Name_num___override(p, i)
                } else {
                    lean_dec(i);
                    lean_dec(pre);
                    lean_box(0)
                }
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_PrivateName_0__Lean_privateToUserNameAux(
    n: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l___private_Lean_PrivateName_0__Lean_privateToUserNameAux";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(n) };
    }
    port::object(
        MODULE,
        "Lean.privateToUserNameAux",
        slean_leanobj::crosscheck::Shape::Full,
        &[n],
        || private_to_user_name_aux(n),
        || unsafe { port::original::<FnObj1>(SYM)(n) },
    )
}

/// `Lean.privateToUserName? (n : Name) : Option Name`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_privateToUserName_x3f(n: *mut lean_object) -> *mut lean_object {
    let rust = |n: *mut lean_object| unsafe {
        if l_Lean_isPrivateName(n) == 0 {
            lean_dec(n);
            lean_box(0)
        } else {
            let r = l___private_Lean_PrivateName_0__Lean_privateToUserNameAux(n);
            let o = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(o, 0, r);
            o
        }
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>("l_Lean_privateToUserName_x3f")(n) };
    }
    port::object(
        MODULE,
        "Lean.privateToUserName?",
        slean_leanobj::crosscheck::Shape::Full,
        &[n],
        || rust(n),
        || unsafe { port::original::<FnObj1>("l_Lean_privateToUserName_x3f")(n) },
    )
}

/// `Lean.privateToUserName (n : Name) : Name`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_privateToUserName(n: *mut lean_object) -> *mut lean_object {
    let rust = |n: *mut lean_object| unsafe {
        if l_Lean_isPrivateName(n) == 0 {
            n
        } else {
            l___private_Lean_PrivateName_0__Lean_privateToUserNameAux(n)
        }
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>("l_Lean_privateToUserName")(n) };
    }
    port::object(
        MODULE,
        "Lean.privateToUserName",
        slean_leanobj::crosscheck::Shape::Full,
        &[n],
        || rust(n),
        || unsafe { port::original::<FnObj1>("l_Lean_privateToUserName")(n) },
    )
}

/// `Lean.privatePrefixAux` (private): borrowed; the result is a new reference.
fn private_prefix_aux(mut x: *mut lean_object) -> *mut lean_object {
    unsafe {
        while lean_obj_tag(x) == 1 {
            x = lean_ctor_get(x, 0);
        }
        lean_inc(x);
        x
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_PrivateName_0__Lean_privatePrefixAux(
    x: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l___private_Lean_PrivateName_0__Lean_privatePrefixAux";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(x) };
    }
    port::object(
        MODULE,
        "Lean.privatePrefixAux",
        slean_leanobj::crosscheck::Shape::Full,
        &[],
        || private_prefix_aux(x),
        || unsafe { port::original::<FnObj1>(SYM)(x) },
    )
}

/// The boxed `Lean.privatePrefixAux`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_PrivateName_0__Lean_privatePrefixAux___boxed(
    x: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l___private_Lean_PrivateName_0__Lean_privatePrefixAux(x) };
    unsafe { lean_dec(x) };
    r
}

/// `Lean.privatePrefix? (n : Name) : Option Name`: borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_privatePrefix_x3f(n: *mut lean_object) -> *mut lean_object {
    let rust = || unsafe {
        if l_Lean_isPrivateName(n) == 0 {
            lean_box(0)
        } else {
            let r = l___private_Lean_PrivateName_0__Lean_privatePrefixAux(n);
            let o = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(o, 0, r);
            o
        }
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>("l_Lean_privatePrefix_x3f")(n) };
    }
    port::object(
        MODULE,
        "Lean.privatePrefix?",
        slean_leanobj::crosscheck::Shape::Full,
        &[],
        rust,
        || unsafe { port::original::<FnObj1>("l_Lean_privatePrefix_x3f")(n) },
    )
}

/// The boxed `Lean.privatePrefix?`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_privatePrefix_x3f___boxed(n: *mut lean_object) -> *mut lean_object {
    let r = unsafe { l_Lean_privatePrefix_x3f(n) };
    unsafe { lean_dec(n) };
    r
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_PrivateName, meta_initialize_Lean_PrivateName, initialize_Lean_PrivateName;
    imports: [
        Init_Notation: runtime_initialize_Init_Notation, initialize_Init_Notation,
        Init_Data_Option_Coe: runtime_initialize_Init_Data_Option_Coe, initialize_Init_Data_Option_Coe,
    ];
    globals: [];
    aliases: [l_Lean_privateHeader];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them (Lean's compiled code,
/// which calls them, comes later on the link line).
pub fn entry_points() -> [*const (); 19] {
    [
        l_Lean_mkPrivateNameCore as *const (),
        l_Lean_isPrivateName as *const (),
        l_Lean_isPrivateName___boxed as *const (),
        l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go as *const (),
        l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go___boxed as *const (),
        l_Lean_isPrivatePrefix as *const (),
        l_Lean_isPrivatePrefix___boxed as *const (),
        l___private_Lean_PrivateName_0__Lean_privateToUserNameAux as *const (),
        l_Lean_privateToUserName_x3f as *const (),
        l_Lean_privateToUserName as *const (),
        l___private_Lean_PrivateName_0__Lean_privatePrefixAux as *const (),
        l___private_Lean_PrivateName_0__Lean_privatePrefixAux___boxed as *const (),
        l_Lean_privatePrefix_x3f as *const (),
        l_Lean_privatePrefix_x3f___boxed as *const (),
        runtime_initialize_Lean_PrivateName as *const (),
        meta_initialize_Lean_PrivateName as *const (),
        initialize_Lean_PrivateName as *const (),
        &raw const l_Lean_privateHeader as *const (),
        &raw const PRIVATE_HEADER as *const (),
    ]
}
