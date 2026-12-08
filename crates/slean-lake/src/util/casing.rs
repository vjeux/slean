//! Port of Lake's `Lake.Util.Casing` (`src/lake/Lake/Util/Casing.lean`): converting snake,
//! kebab and lower camel case to upper camel case.
//!
//! Lake code never runs under a heartbeat budget, so the port follows the Lean source rather
//! than the compiled code's allocations, and its cross-check compares results and sharing only.

use slean_leanobj::port;
use slean_meta::lean::{self as l, Fn1, FnInit, InitFlags};
use slean_meta::original;
use slean_rt::lean::*;

const MODULE: &str = "Lake.Util.Casing";

unsafe extern "C" {
    fn l_Lean_Name_str___override(p: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
    fn runtime_initialize_Init_Data_String_Basic(builtin: u8) -> *mut lean_object;
    fn runtime_initialize_Init_Data_String_Modify(builtin: u8) -> *mut lean_object;
    fn runtime_initialize_Init_Data_String_Search(builtin: u8) -> *mut lean_object;
    fn runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin: u8) -> *mut lean_object;
    fn initialize_Init_Data_String_Basic(builtin: u8) -> *mut lean_object;
    fn initialize_Init_Data_String_Modify(builtin: u8) -> *mut lean_object;
    fn initialize_Init_Data_String_Search(builtin: u8) -> *mut lean_object;
    fn initialize_Init_Data_Iterators_Consumers_Collect(builtin: u8) -> *mut lean_object;
}

/// `toUpperCamelCaseString` on UTF-8: the parts between `_` and `-` (empty ones included), each
/// with its first character upper-cased by `Char.toUpper` (ASCII letters only), concatenated.
pub fn upper_camel_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut start = true;
    for c in s.chars() {
        if c == '_' || c == '-' {
            start = true;
            continue;
        }
        out.push(if start { c.to_ascii_uppercase() } else { c });
        start = false;
    }
    out
}

/// `toUpperCamelCaseString` on Lean objects; consumes `s`.
unsafe fn upper_camel_case_string(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        let bytes = std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1);
        // SAFETY: Lean strings are UTF-8.
        let out = upper_camel_case(std::str::from_utf8_unchecked(bytes));
        lean_dec(s);
        lean_mk_string_from_bytes(out.as_ptr().cast(), out.len())
    }
}

/// `toUpperCamelCase` on a `Name`; consumes `n`. Every `.str` component is rebuilt (as
/// `Name.mkStr` does), and a `.num` component or `.anonymous` ends the walk, returned as is.
unsafe fn upper_camel_case_name(n: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_is_scalar(n) || lean_obj_tag(n) != 1 {
            return n;
        }
        let pre = lean_ctor_get(n, 0);
        let s = lean_ctor_get(n, 1);
        lean_inc(pre);
        lean_inc(s);
        lean_dec(n);
        let pre = upper_camel_case_name(pre);
        l_Lean_Name_str___override(pre, upper_camel_case_string(s))
    }
}

/// `Lake.toUpperCamelCaseString (str : String) : String`.
///
/// # Safety
/// Called by Lean with an owned `String`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_toUpperCamelCaseString(s: *mut lean_object) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe { original!(Fn1, "l_Lake_toUpperCamelCaseString")(s) };
    }
    l::object(
        MODULE,
        "Lake.toUpperCamelCaseString",
        &[s],
        || unsafe { upper_camel_case_string(s) },
        || unsafe { original!(Fn1, "l_Lake_toUpperCamelCaseString")(s) },
    )
}

/// `Lake.toUpperCamelCase (name : Name) : Name`.
///
/// # Safety
/// Called by Lean with an owned `Name`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_toUpperCamelCase(n: *mut lean_object) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe { original!(Fn1, "l_Lake_toUpperCamelCase")(n) };
    }
    l::object(
        MODULE,
        "Lake.toUpperCamelCase",
        &[n],
        || unsafe { upper_camel_case_name(n) },
        || unsafe { original!(Fn1, "l_Lake_toUpperCamelCase")(n) },
    )
}

static INIT: InitFlags = InitFlags::new();

/// # Safety
/// Lean's module initializer protocol.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn runtime_initialize_Lake_Util_Casing(builtin: u8) -> *mut lean_object {
    unsafe {
        if !port::enabled(MODULE) {
            return original!(FnInit, "runtime_initialize_Lake_Util_Casing")(builtin);
        }
        if l::once(&INIT.runtime) {
            return l::io_ok_unit();
        }
        port::without_heartbeat_budget(MODULE);
        lean_initialize_runtime_module();
        l::run_inits(&[
            &|| runtime_initialize_Init_Data_String_Basic(builtin),
            &|| runtime_initialize_Init_Data_String_Modify(builtin),
            &|| runtime_initialize_Init_Data_String_Search(builtin),
            &|| runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin),
        ])
    }
}

/// # Safety
/// Lean's module initializer protocol.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn meta_initialize_Lake_Util_Casing(builtin: u8) -> *mut lean_object {
    unsafe {
        if !port::enabled(MODULE) {
            return original!(FnInit, "meta_initialize_Lake_Util_Casing")(builtin);
        }
        l::once(&INIT.meta);
        l::io_ok_unit()
    }
}

/// # Safety
/// Lean's module initializer protocol.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn initialize_Lake_Util_Casing(builtin: u8) -> *mut lean_object {
    unsafe {
        if !port::enabled(MODULE) {
            return original!(FnInit, "initialize_Lake_Util_Casing")(builtin);
        }
        if l::once(&INIT.all) {
            return l::io_ok_unit();
        }
        l::run_inits(&[
            &|| initialize_Init_Data_String_Basic(builtin),
            &|| initialize_Init_Data_String_Modify(builtin),
            &|| initialize_Init_Data_String_Search(builtin),
            &|| initialize_Init_Data_Iterators_Consumers_Collect(builtin),
            &|| runtime_initialize_Lake_Util_Casing(builtin),
            &|| meta_initialize_Lake_Util_Casing(builtin),
        ])
    }
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lake_toUpperCamelCaseString as *const (),
        l_Lake_toUpperCamelCase as *const (),
        runtime_initialize_Lake_Util_Casing as *const (),
        meta_initialize_Lake_Util_Casing as *const (),
        initialize_Lake_Util_Casing as *const (),
    ]
}

#[cfg(test)]
mod tests {
    use super::upper_camel_case;

    #[test]
    fn upper_camel_case_matches_lake() {
        // `Lake.toUpperCamelCaseString` on these, evaluated by Lean v4.36.0.
        for (s, expected) in [
            ("foo_bar", "FooBar"),
            ("foo-bar", "FooBar"),
            ("fooBar", "FooBar"),
            ("_foo__bar_", "FooBar"),
            ("", ""),
            ("-", ""),
            ("élan_x", "élanX"),
            ("a1_2b", "A12b"),
        ] {
            assert_eq!(upper_camel_case(s), expected, "{s}");
        }
    }
}
