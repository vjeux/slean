//! Port of Lean v4.36.0's `src/Lean/Elab/ErrorUtils.lean` (Copyright Lean FRO, Apache 2.0):
//! English ordinals (`Nat.toOrdinal`), Oxford-comma lists (`List.toOxford`) and plurals
//! (`Nat.plural`) for error messages, with their `String` and `MessageData` instances.
//!
//! The reference port in the PORT-DESIGN.md style: one function per definition, written from
//! the Lean source over lean-abi's views; below them, each compiled symbol is exported through
//! the swap and check machinery (`entry!`: `SLEAN_RUST`, `SLEAN_RUST_CHECK`), with the
//! convention of the compiled signature (borrowed parameters `@&`, owned ones consumed); the
//! module's initializers set its globals (`module_init!`).

use lean_abi::lean::elab::error_utils::{HasOxfordStrings, HasPluralDefaults};
use lean_abi::lean::message::MessageData;
use lean_abi::{Closure, Handle, List, Nat, Obj, Str, entry, lean_object, module_init};

const MODULE: &str = "Lean.Elab.ErrorUtils";
type O = *mut lean_object;

unsafe extern "C" {
    // Compiled Lean (Init, Lean.Message) called from here; typed calls replace these once the
    // generated skeletons land.
    fn l_Nat_reprFast(n: O) -> O;
    fn l_Lean_MessageData_ofFormat(f: O) -> O;
    fn l_Lean_stringToMessageData(s: O) -> O;
    static l_Lean_MessageData_nil: O;
}

/// `Nat.repr n`.
fn nat_repr(n: Nat) -> Str {
    unsafe { Str::from_raw(l_Nat_reprFast(n.into_raw())) }
}

/// `Nat.toOrdinal : Nat -> String`
pub fn to_ordinal(n: Nat) -> Str {
    const NAMES: [&str; 11] = [
        "zeroth", "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth",
        "ninth", "tenth",
    ];
    if let Some(k) = n.small().filter(|k| *k <= 10) {
        return Str::new(NAMES[k]);
    }
    let suffix = match (n.rem_u64(100), n.rem_u64(10)) {
        (11..=19, _) => "th",
        (_, 2) => "nd",
        (_, 3) => "rd",
        _ => "th",
    };
    Str::new(&format!("{}{suffix}", nat_repr(n).as_str()))
}

/// `String.text`-like constant of `instHasOxfordStrings MessageData`: `MessageData.ofFormat (.text s)`.
fn md_of_text(s: &str) -> MessageData {
    // `Format.text s` is constructor 3 of `Std.Format`.
    let f = Obj::ctor(3, [lean_abi::obj::into_obj(Str::new(s))], 0);
    unsafe { MessageData::from_raw(l_Lean_MessageData_ofFormat(f.into_raw())) }
}

/// `instance : HasOxfordStrings String`
pub fn inst_has_oxford_strings_string() -> HasOxfordStrings<Str> {
    HasOxfordStrings::mk(
        Str::new(""),
        Str::new(" and "),
        Str::new(", "),
        Str::new(", and "),
    )
}

/// `instance : HasOxfordStrings MessageData`
pub fn inst_has_oxford_strings_message_data() -> HasOxfordStrings<MessageData> {
    HasOxfordStrings::mk(
        md_of_text(""),
        md_of_text(" and "),
        md_of_text(", "),
        md_of_text(", and "),
    )
}

/// `List.toOxford [Append α] [HasOxfordStrings α] : List α -> α`, with `Append α`'s single
/// field, its `append` function, standing for the instance. All arguments owned.
pub fn to_oxford<T: Handle>(append: &Closure, strs: &HasOxfordStrings<T>, xs: &List<T>) -> T {
    let app = |a: T, b: T| unsafe {
        T::from_raw(
            append
                .apply2(lean_abi::obj::into_obj(a), lean_abi::obj::into_obj(b))
                .into_raw(),
        )
    };
    let items: Vec<&T> = xs.iter().collect();
    match items.as_slice() {
        [] => strs.emp().clone(),
        [a] => (*a).clone(),
        [a, b] => app(app((*a).clone(), strs.and().clone()), (*b).clone()),
        [a, b, c] => app(
            app(
                app(app((*a).clone(), strs.comma().clone()), (*b).clone()),
                strs.comma_and().clone(),
            ),
            (*c).clone(),
        ),
        [a, ..] => {
            let (_, rest) = xs.view().unwrap();
            app(
                app((*a).clone(), strs.comma().clone()),
                to_oxford(append, strs, rest),
            )
        }
    }
}

/// `instance : HasPluralDefaults String`'s `plural`: `(· ++ "s")`.
pub fn plural_string(x: Str) -> Str {
    Str::new(&format!("{}s", x.as_str()))
}

/// `instance : HasPluralDefaults MessageData`'s `plural`: `m!"{·}s"`.
pub fn plural_message_data(x: MessageData) -> MessageData {
    let s = unsafe { MessageData::from_raw(l_Lean_stringToMessageData(Str::new("s").into_raw())) };
    MessageData::compose(x, s)
}

/// `Nat.plural [HasPluralDefaults α] (count : Nat) (singular : α := ...) (plural : α := ...) : α`
/// (its `_redArg` form, the defaults already applied by the caller).
pub fn plural<T: Handle>(count: &Nat, singular: &T, plural: &T) -> T {
    if count.small() == Some(1) {
        singular.clone()
    } else {
        plural.clone()
    }
}

// ----- The compiled symbols -----

/// A borrowed parameter as a view.
unsafe fn borrowed<'a, T: Handle>(p: &'a O) -> &'a T {
    unsafe { &*(p as *const O as *const T) }
}

entry!(MODULE, "Nat.toOrdinal",
    fn l___private_Lean_Elab_ErrorUtils_0__Nat_toOrdinal(n: O) -> O, owned [n],
    to_ordinal(Nat::from_raw(n)).into_raw());

entry!(MODULE, "List.toOxford",
    fn l___private_Lean_Elab_ErrorUtils_0__List_toOxford___redArg(append: O, strs: O, xs: O) -> O, owned [append, strs, xs], {
    let append = Closure::from_raw(append);
    let strs = HasOxfordStrings::<Obj>::from_raw(strs);
    let xs = List::<Obj>::from_raw(xs);
    to_oxford(&append, &strs, &xs).into_raw()
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__List_toOxford(
    _alpha: O,
    append: O,
    strs: O,
    xs: O,
) -> O {
    unsafe { l___private_Lean_Elab_ErrorUtils_0__List_toOxford___redArg(append, strs, xs) }
}

entry!(MODULE, "Nat.plural",
    fn l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg(count: O, singular: O, plural_: O) -> O, owned [], {
    plural::<Obj>(borrowed::<Nat>(&count), borrowed(&singular), borrowed(&plural_)).into_raw()
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg___boxed(
    count: O,
    singular: O,
    plural_: O,
) -> O {
    unsafe {
        let r = l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg(count, singular, plural_);
        drop((
            Obj::from_raw(count),
            Obj::from_raw(singular),
            Obj::from_raw(plural_),
        ));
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
        drop((
            Obj::from_raw(plural_),
            Obj::from_raw(singular),
            Obj::from_raw(count),
            Obj::from_raw(inst),
        ));
        r
    }
}

entry!(MODULE, "Lean.instHasPluralDefaultsString",
    fn l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString___lam__0(x: O) -> O, owned [x],
    plural_string(Str::from_raw(x)).into_raw());

entry!(MODULE, "Lean.instHasPluralDefaultsMessageData",
    fn l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData___lam__0(x: O) -> O, owned [x],
    plural_message_data(MessageData::from_raw(x)).into_raw());

#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsString: O =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData: O =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString: O =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData: O =
    std::ptr::null_mut();

/// A closure over a one-argument exported function.
fn closure1(f: unsafe extern "C" fn(O) -> O) -> Closure {
    unsafe {
        Closure::from_raw(slean_rt::lean::lean_alloc_closure(
            f as *mut core::ffi::c_void,
            1,
            0,
        ))
    }
}

/// Sets a global to a persistent object.
unsafe fn set_global(g: *mut O, v: Obj) {
    unsafe {
        let p = v.into_raw();
        slean_rt::lean::lean_mark_persistent(p);
        *g = p;
    }
}

module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Elab_ErrorUtils, meta_initialize_Lean_Elab_ErrorUtils, initialize_Lean_Elab_ErrorUtils;
    imports: [Lean_Message: runtime_initialize_Lean_Message, initialize_Lean_Message];
    globals: [
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsString,
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData,
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString,
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData,
    ];
    aliases: [];
    runtime: |_| unsafe {
        set_global(&raw mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsString, lean_abi::obj::into_obj(inst_has_oxford_strings_string()));
        set_global(&raw mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData, lean_abi::obj::into_obj(inst_has_oxford_strings_message_data()));
        let plural_s = HasPluralDefaults::mk(Str::new(""), closure1(l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString___lam__0));
        set_global(&raw mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString, lean_abi::obj::into_obj(plural_s));
        // `MessageData.nil`, a global of Lean.Message (a new reference).
        let nil = (*(&raw const l_Lean_MessageData_nil as *const MessageData)).clone();
        let plural_md = HasPluralDefaults::mk(nil, closure1(l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData___lam__0));
        set_global(&raw mut l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData, lean_abi::obj::into_obj(plural_md));
        None
    };
    meta: |_| None;
}

/// Every exported symbol, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l___private_Lean_Elab_ErrorUtils_0__Nat_toOrdinal as *const (),
        l___private_Lean_Elab_ErrorUtils_0__List_toOxford___redArg as *const (),
        l___private_Lean_Elab_ErrorUtils_0__List_toOxford as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural___redArg___boxed as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Nat_plural___boxed as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString___lam__0 as *const (),
        l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData___lam__0
            as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsString as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasOxfordStringsMessageData
            as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsString
            as *const (),
        &raw const l___private_Lean_Elab_ErrorUtils_0__Lean_instHasPluralDefaultsMessageData
            as *const (),
        runtime_initialize_Lean_Elab_ErrorUtils as *const (),
        meta_initialize_Lean_Elab_ErrorUtils as *const (),
        initialize_Lean_Elab_ErrorUtils as *const (),
    ]
}
