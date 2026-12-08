//! Port of Lean v4.36.0's `src/Lean/Elab/ErrorUtils.lean` (Copyright Lean FRO, Apache 2.0):
//! English ordinals (`Nat.toOrdinal`), Oxford-comma lists (`List.toOxford`) and plurals
//! (`Nat.plural`) for error messages, with their `String` and `MessageData` instances.

use slean_leanobj::compiled::{O, alloc, apply, field};
use slean_leanobj::entry;
use slean_leanobj::statics::{ObjOnce, StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Elab.ErrorUtils";

unsafe extern "C" {
    // `Lean.Message`, `Init` (not ported / stays Lean).
    fn l_Nat_reprFast(n: O) -> O;
    fn l_Lean_MessageData_ofFormat(f: O) -> O;
    fn l_Lean_stringToMessageData(s: O) -> O;
    static l_Lean_MessageData_nil: O;
}

macro_rules! strings {
    ($($name:ident = $s:literal;)*) => {
        $(static $name: StaticString<{ $s.len() + 1 }> = slean_leanobj::static_string!($s);)*
    };
}

strings! {
    TH = "th";
    RD = "rd";
    ND = "nd";
    TENTH = "tenth";
    NINTH = "ninth";
    EIGHTH = "eighth";
    SEVENTH = "seventh";
    SIXTH = "sixth";
    FIFTH = "fifth";
    FOURTH = "fourth";
    THIRD = "third";
    SECOND = "second";
    FIRST = "first";
    ZEROTH = "zeroth";
    EMPTY = "";
    AND = " and ";
    COMMA = ", ";
    COMMA_AND = ", and ";
    S = "s";
}

/// `n.toOrdinal`: owned.
fn to_ordinal(n: O) -> O {
    unsafe {
        let names: [&'static dyn Fn() -> O; 11] = [
            &|| ZEROTH.get(),
            &|| FIRST.get(),
            &|| SECOND.get(),
            &|| THIRD.get(),
            &|| FOURTH.get(),
            &|| FIFTH.get(),
            &|| SIXTH.get(),
            &|| SEVENTH.get(),
            &|| EIGHTH.get(),
            &|| NINTH.get(),
            &|| TENTH.get(),
        ];
        for (k, name) in names.iter().enumerate() {
            if lean_nat_dec_eq(n, lean_unsigned_to_nat(k as u32)) != 0 {
                lean_dec(n);
                return name();
            }
        }
        let ten = lean_unsigned_to_nat(10);
        let by_100 = lean_nat_mod(n, lean_unsigned_to_nat(100));
        let teen = if lean_nat_dec_lt(ten, by_100) == 0 {
            lean_dec(by_100);
            false
        } else {
            let r = lean_nat_dec_lt(by_100, lean_unsigned_to_nat(20)) != 0;
            lean_dec(by_100);
            r
        };
        let suffix = if teen {
            TH.get()
        } else {
            let by_10 = lean_nat_mod(n, ten);
            if lean_nat_dec_eq(by_10, lean_unsigned_to_nat(2)) != 0 {
                lean_dec(by_10);
                ND.get()
            } else {
                let three = lean_nat_dec_eq(by_10, lean_unsigned_to_nat(3)) != 0;
                lean_dec(by_10);
                if three { RD.get() } else { TH.get() }
            }
        };
        lean_string_append(l_Nat_reprFast(n), suffix)
    }
}

entry!(MODULE, "Nat.toOrdinal",
    fn l___private_Lean_Elab_ErrorUtils_0__Nat_toOrdinal(n: O) -> O, owned [n], to_ordinal(n));

/// `instance : HasOxfordStrings String`.
static OXFORD_STRING: StaticCtor<4, 0> = StaticCtor::new(
    0,
    [
        SyncPtr::of(&EMPTY),
        SyncPtr::of(&AND),
        SyncPtr::of(&COMMA),
        SyncPtr::of(&COMMA_AND),
    ],
    [],
);
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsString: SyncPtr =
    SyncPtr::of(&OXFORD_STRING);

// `instance : HasOxfordStrings MessageData`: each string as `MessageData.ofFormat (.text s)`.
static EMPTY_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&EMPTY)], []);
static AND_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&AND)], []);
static COMMA_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&COMMA)], []);
static COMMA_AND_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&COMMA_AND)], []);
static EMPTY_MD: ObjOnce = ObjOnce::new();
static AND_MD: ObjOnce = ObjOnce::new();
static COMMA_MD: ObjOnce = ObjOnce::new();
static COMMA_AND_MD: ObjOnce = ObjOnce::new();
static OXFORD_MD: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn empty_md() -> O {
    unsafe { l_Lean_MessageData_ofFormat(EMPTY_T.get()) }
}
unsafe extern "C-unwind" fn and_md() -> O {
    unsafe { l_Lean_MessageData_ofFormat(AND_T.get()) }
}
unsafe extern "C-unwind" fn comma_md() -> O {
    unsafe { l_Lean_MessageData_ofFormat(COMMA_T.get()) }
}
unsafe extern "C-unwind" fn comma_and_md() -> O {
    unsafe { l_Lean_MessageData_ofFormat(COMMA_AND_T.get()) }
}
unsafe extern "C-unwind" fn oxford_md() -> O {
    unsafe {
        let comma_and = COMMA_AND_MD.get(comma_and_md);
        let comma = COMMA_MD.get(comma_md);
        let and = AND_MD.get(and_md);
        let emp = EMPTY_MD.get(empty_md);
        alloc(0, &[emp, and, comma, comma_and])
    }
}

#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData: O =
    std::ptr::null_mut();

/// `as.toOxford` (`List.toOxford._redArg instAppend instHasOxfordStrings as`): all owned.
fn to_oxford(append: O, strs: O, xs: O) -> O {
    unsafe {
        if lean_obj_tag(xs) == 0 {
            lean_dec(append);
            let emp = field(strs, 0);
            lean_dec_ref(strs);
            return emp;
        }
        let tail = lean_ctor_get(xs, 1);
        if lean_obj_tag(tail) == 0 {
            lean_dec_ref(strs);
            lean_dec(append);
            let head = field(xs, 0);
            lean_dec_ref(xs);
            return head;
        }
        lean_inc_ref(tail);
        let tail2 = lean_ctor_get(tail, 1);
        if lean_obj_tag(tail2) == 0 {
            // `a ++ and ++ b`.
            let a = field(xs, 0);
            lean_dec_ref(xs);
            let b = field(tail, 0);
            lean_dec_ref(tail);
            let and = field(strs, 1);
            lean_dec_ref(strs);
            lean_inc(append);
            let r = apply(append, &[a, and]);
            return apply(append, &[r, b]);
        }
        let tail3 = lean_ctor_get(tail2, 1);
        if lean_obj_tag(tail3) == 0 {
            // `a ++ comma ++ b ++ commaAnd ++ c`.
            lean_inc_ref(tail2);
            let a = field(xs, 0);
            lean_dec_ref(xs);
            let b = field(tail, 0);
            lean_dec_ref(tail);
            let c = field(tail2, 0);
            lean_dec_ref(tail2);
            let comma = field(strs, 2);
            let comma_and = field(strs, 3);
            lean_dec_ref(strs);
            lean_inc_n(append, 3);
            let r = apply(append, &[a, comma]);
            let r = apply(append, &[r, b]);
            let r = apply(append, &[r, comma_and]);
            return apply(append, &[r, c]);
        }
        // `a ++ comma ++ as.toOxford`.
        let a = field(xs, 0);
        lean_dec_ref(xs);
        let comma = lean_ctor_get(strs, 2);
        lean_inc_n(append, 2);
        lean_inc(comma);
        let r = apply(append, &[a, comma]);
        let rest = to_oxford(append, strs, tail);
        apply(append, &[r, rest])
    }
}

entry!(MODULE, "List.toOxford",
    fn l___private_Lean_Elab_ErrorUtils_0__List_toOxford___redArg(append: O, strs: O, xs: O) -> O, owned [append, strs, xs],
    to_oxford(append, strs, xs));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__List_toOxford(
    _alpha: O,
    append: O,
    strs: O,
    xs: O,
) -> O {
    unsafe { l___private_Lean_Elab_ErrorUtils_0__List_toOxford___redArg(append, strs, xs) }
}

/// `instance : HasPluralDefaults String`'s `plural` (`(· ++ "s")`): owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString___lam__0(
    x: O,
) -> O {
    unsafe { lean_string_append(x, S.get()) }
}

static PLURAL_STRING_F: StaticClosure = StaticClosure::new(
    l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString___lam__0 as *const c_void,
    1,
);
static PLURAL_STRING: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&EMPTY), SyncPtr::of(&PLURAL_STRING_F)], []);
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString: SyncPtr =
    SyncPtr::of(&PLURAL_STRING);

static S_MD: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn s_md() -> O {
    unsafe { l_Lean_stringToMessageData(S.get()) }
}

/// `instance : HasPluralDefaults MessageData`'s `plural` (`m!"{·}s"`): owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData___lam__0(
    x: O,
) -> O {
    unsafe {
        let s = S_MD.get(s_md);
        // `MessageData.compose x s`.
        alloc(7, &[x, s])
    }
}

static PLURAL_MD_F: StaticClosure = StaticClosure::new(
    l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData___lam__0
        as *const c_void,
    1,
);
static PLURAL_MD: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn plural_md() -> O {
    unsafe { alloc(0, &[l_Lean_MessageData_nil, PLURAL_MD_F.get()]) }
}

#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData: O =
    std::ptr::null_mut();

/// `count.plural singular plural`: all borrowed.
fn plural(count: O, singular: O, plural: O) -> O {
    unsafe {
        let r = if lean_nat_dec_eq(count, lean_unsigned_to_nat(1)) == 0 {
            plural
        } else {
            singular
        };
        lean_inc(r);
        r
    }
}

entry!(MODULE, "Nat.plural",
    fn l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg(count: O, singular: O, plural_: O) -> O, owned [],
    plural(count, singular, plural_));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg___boxed(
    count: O,
    singular: O,
    plural_: O,
) -> O {
    unsafe {
        let r = l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg(count, singular, plural_);
        lean_dec(plural_);
        lean_dec(singular);
        lean_dec(count);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__Nat_plural(
    _alpha: O,
    _inst: O,
    count: O,
    singular: O,
    plural_: O,
) -> O {
    unsafe { l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg(count, singular, plural_) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__Nat_plural___boxed(
    alpha: O,
    inst: O,
    count: O,
    singular: O,
    plural_: O,
) -> O {
    unsafe {
        let r =
            l___private_Lean_Elab_ErrorUtils_0__Nat_plural(alpha, inst, count, singular, plural_);
        lean_dec(plural_);
        lean_dec(singular);
        lean_dec(count);
        lean_dec_ref(inst);
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Elab_ErrorUtils, meta_initialize_Lean_Elab_ErrorUtils, initialize_Lean_Elab_ErrorUtils;
    imports: [Lean_Message: runtime_initialize_Lean_Message, initialize_Lean_Message];
    globals: [
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData,
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData,
    ];
    aliases: [
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsString,
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString,
    ];
    runtime: |_| unsafe {
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData = OXFORD_MD.get(oxford_md);
        lean_mark_persistent(l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData);
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData = PLURAL_MD.get(plural_md);
        lean_mark_persistent(l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l___private_Lean_Elab_ErrorUtils_0__Nat_toOrdinal as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsString as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData
            as *const (),
        l___private_Lean_Elab_ErrorUtils_0__List_toOxford___redArg as *const (),
        l___private_Lean_Elab_ErrorUtils_0__List_toOxford as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString___lam__0 as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString
            as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData___lam__0
            as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData
            as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg___boxed as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural___boxed as *const (),
        runtime_initialize_Lean_Elab_ErrorUtils as *const (),
        meta_initialize_Lean_Elab_ErrorUtils as *const (),
        initialize_Lean_Elab_ErrorUtils as *const (),
    ]
}
