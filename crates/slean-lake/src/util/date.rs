//! Port of Lake's `Lake.Util.Date` (`src/lake/Lake/Util/Date.lean`): year-month-day dates,
//! their validation, parsing, printing and JSON, and the derived instances.
//!
//! `Date` is a structure of three `Nat`s (year, month, day). Lake code is not under a heartbeat
//! budget.

use crate::build::trace::{append, ctor1, mk_str, nest_group, text};
use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::SyncPtr;
use slean_rt::lean::*;
use std::cmp::Ordering;

const MODULE: &str = "Lake.Util.Date";

type Obj = *mut lean_object;

unsafe extern "C" {
    fn l_String_toNat_x3f(s: Obj) -> Obj;
    fn l_Nat_reprFast(n: Obj) -> Obj;
    fn l_Std_Format_bracket(l: Obj, f: Obj, r: Obj) -> Obj;
}

unsafe fn bytes<'a>(s: Obj) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1) }
}

/// A small `Nat` as a `u64`, or `None` for a big number (whose cases go to the original).
unsafe fn small(n: Obj) -> Option<u64> {
    lean_is_scalar(n).then(|| lean_unbox(n) as u64)
}

/// `maxDay y m`: 29 or 28 for February (leap years), else 30/31 alternating, switching at August.
pub fn max_day(y: u64, m: u64) -> u64 {
    if m == 2 {
        if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) {
            29
        } else {
            28
        }
    } else if m <= 7 {
        30 + m % 2
    } else {
        31 - m % 2
    }
}

/// `ofValid? y m d`: the date when the month is 1–12 and the day 1–`maxDay`.
pub fn valid(y: u64, m: u64, d: u64) -> bool {
    (1..=12).contains(&m) && d >= 1 && d <= max_day(y, m)
}

unsafe fn date(y: Obj, m: Obj, d: Obj) -> Obj {
    unsafe {
        let o = lean_alloc_ctor(0, 3, 0);
        lean_ctor_set(o, 0, y);
        lean_ctor_set(o, 1, m);
        lean_ctor_set(o, 2, d);
        o
    }
}

/// # Safety
/// Called by Lean with borrowed numbers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Date_maxDay(y: Obj, m: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj, Obj) -> Obj;
    const SYM: &str = "l_Lake_Date_maxDay";
    let (Some(yv), Some(mv)) = (unsafe { small(y) }, unsafe { small(m) }) else {
        return unsafe { port::original::<F>(SYM)(y, m) };
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(y, m) };
    }
    port::object(
        MODULE,
        "Lake.Date.maxDay",
        Shape::Full,
        &[],
        || lean_box(max_day(yv, mv) as usize),
        || unsafe { port::original::<F>(SYM)(y, m) },
    )
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Date_maxDay___boxed(y: Obj, m: Obj) -> Obj {
    unsafe {
        let r = l_Lake_Date_maxDay(y, m);
        lean_dec(y);
        lean_dec(m);
        r
    }
}

/// `ofValid?` on owned numbers.
unsafe fn of_valid(y: Obj, m: Obj, d: Obj) -> Option<Obj> {
    unsafe {
        let ok = match (small(y), small(m), small(d)) {
            (Some(y), Some(m), Some(d)) => valid(y, m, d),
            // A big month or day is never valid; a big year only matters through `maxDay` for
            // February (its leap-year test), which the original computes.
            _ => return None,
        };
        if ok {
            Some(ctor1(1, date(y, m, d)))
        } else {
            lean_dec(y);
            lean_dec(m);
            lean_dec(d);
            Some(lean_box(0))
        }
    }
}

/// # Safety
/// Called by Lean with owned numbers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Date_ofValid_x3f(y: Obj, m: Obj, d: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj, Obj, Obj) -> Obj;
    const SYM: &str = "l_Lake_Date_ofValid_x3f";
    let all_small = unsafe { small(y).is_some() && small(m).is_some() && small(d).is_some() };
    if !port::enabled(MODULE) || !all_small {
        return unsafe { port::original::<F>(SYM)(y, m, d) };
    }
    port::object(
        MODULE,
        "Lake.Date.ofValid?",
        Shape::Full,
        &[y, m, d],
        || unsafe { of_valid(y, m, d).unwrap() },
        || unsafe { port::original::<F>(SYM)(y, m, d) },
    )
}

/// `ofString? t`: three `-`-separated decimal numbers forming a valid date.
unsafe fn of_string(t: &[u8]) -> Option<Obj> {
    unsafe {
        let parts: Vec<&[u8]> = t.split(|&c| c == b'-').collect();
        let [y, m, d] = parts.as_slice() else {
            return Some(lean_box(0));
        };
        let mut nums = Vec::new();
        for p in [y, m, d] {
            let n = l_String_toNat_x3f(mk_str(p));
            if lean_is_scalar(n) {
                nums.iter().for_each(|&o| lean_dec(o));
                return Some(lean_box(0));
            }
            let v = lean_ctor_get(n, 0);
            lean_inc(v);
            lean_dec(n);
            nums.push(v);
        }
        let r = match (small(nums[0]), small(nums[1]), small(nums[2])) {
            (Some(_), Some(_), Some(_)) => of_valid(nums[0], nums[1], nums[2]),
            _ => None,
        };
        if r.is_none() {
            nums.iter().for_each(|&o| lean_dec(o));
        }
        r
    }
}

/// # Safety
/// Called by Lean with an owned string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Date_ofString_x3f(s: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj) -> Obj;
    const SYM: &str = "l_Lake_Date_ofString_x3f";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(s) };
    }
    // Numbers beyond a scalar are left to the original.
    let Some(r) = (unsafe { of_string(bytes(s)) }) else {
        return unsafe { port::original::<F>(SYM)(s) };
    };
    unsafe { lean_dec(r) };
    port::object(
        MODULE,
        "Lake.Date.ofString?",
        Shape::Full,
        &[s],
        || unsafe {
            let r = of_string(bytes(s)).unwrap();
            lean_dec(s);
            r
        },
        || unsafe { port::original::<F>(SYM)(s) },
    )
}

/// `Date.toString`: `YYYY-MM-DD`, each number zero-padded (`zpad`) to at least 4, 2, 2 digits.
unsafe fn to_string(d: Obj) -> Vec<u8> {
    unsafe {
        let mut out = Vec::new();
        for (i, width) in [(0u32, 4usize), (1, 2), (2, 2)] {
            if i > 0 {
                out.push(b'-');
            }
            let n = lean_ctor_get(d, i);
            lean_inc(n);
            let s = l_Nat_reprFast(n);
            let b = bytes(s);
            out.extend(std::iter::repeat_n(b'0', width.saturating_sub(b.len())));
            out.extend_from_slice(b);
            lean_dec(s);
        }
        out
    }
}

/// # Safety
/// Called by Lean with an owned date.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Date_toString(d: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj) -> Obj;
    const SYM: &str = "l_Lake_Date_toString";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(d) };
    }
    port::object(
        MODULE,
        "Lake.Date.toString",
        Shape::Full,
        &[d],
        || unsafe {
            let s = mk_str(&to_string(d));
            lean_dec(d);
            s
        },
        || unsafe { port::original::<F>(SYM)(d) },
    )
}

/// `Date.toJson`: `Json.str d.toString`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Date_toJson(d: Obj) -> Obj {
    unsafe { ctor1(3, l_Lake_Date_toString(d)) }
}

/// `Date.fromJson?`: a JSON string holding a valid date, else `expected date`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Date_fromJson_x3f(j: Obj) -> Obj {
    unsafe {
        let err = || ctor1(0, mk_str(b"expected date"));
        if lean_is_scalar(j) || lean_obj_tag(j) != 3 {
            lean_dec(j);
            return err();
        }
        let s = lean_ctor_get(j, 0);
        lean_inc(s);
        lean_dec(j);
        let r = l_Lake_Date_ofString_x3f(s);
        if lean_is_scalar(r) {
            return err();
        }
        let d = lean_ctor_get(r, 0);
        lean_inc(d);
        lean_dec(r);
        ctor1(1, d)
    }
}

/// The derived `Ord`: years, then months, then days.
unsafe fn cmp(a: Obj, b: Obj) -> Ordering {
    unsafe {
        for i in 0..3 {
            let (x, y) = (lean_ctor_get(a, i), lean_ctor_get(b, i));
            if lean_nat_dec_lt(x, y) != 0 {
                return Ordering::Less;
            }
            if lean_nat_dec_eq(x, y) == 0 {
                return Ordering::Greater;
            }
        }
        Ordering::Equal
    }
}

/// # Safety
/// Called by Lean with borrowed dates.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instOrdDate_ord(a: Obj, b: Obj) -> u8 {
    match unsafe { cmp(a, b) } {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instOrdDate_ord___boxed(a: Obj, b: Obj) -> Obj {
    unsafe {
        let r = l_Lake_instOrdDate_ord(a, b);
        lean_dec(a);
        lean_dec(b);
        lean_box(r as usize)
    }
}

macro_rules! dec_eq {
    ($sym:ident, $boxed:ident) => {
        /// The derived `DecidableEq`: equal fields.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym(a: Obj, b: Obj) -> u8 {
            u8::from(unsafe { cmp(a, b) } == Ordering::Equal)
        }
        /// # Safety
        /// The boxed calling convention.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(a: Obj, b: Obj) -> Obj {
            unsafe {
                let r = $sym(a, b);
                lean_dec(a);
                lean_dec(b);
                lean_box(r as usize)
            }
        }
    };
}

dec_eq!(
    l_Lake_instDecidableEqDate_decEq,
    l_Lake_instDecidableEqDate_decEq___boxed
);
dec_eq!(
    l_Lake_instDecidableEqDate,
    l_Lake_instDecidableEqDate___boxed
);

/// The derived `Repr`: `{ year := …, month := …, day := … }`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprDate_repr___redArg(d: Obj) -> Obj {
    unsafe {
        let mut body = lean_box(0);
        for (i, name) in ["year", "month", "day"].iter().enumerate() {
            if i > 0 {
                body = append(append(body, text(",")), lean_box(1));
            }
            let n = lean_ctor_get(d, i as u32);
            lean_inc(n);
            let v = ctor1(3, l_Nat_reprFast(n));
            body = append(
                append(append(body, text(name)), text(" := ")),
                nest_group(name.len() as i64 + 4, v),
            );
        }
        lean_dec(d);
        l_Std_Format_bracket(mk_str(b"{ "), body, mk_str(b" }"))
    }
}

/// # Safety
/// Called by Lean with an owned date and a borrowed precedence.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprDate_repr(d: Obj, _prec: Obj) -> Obj {
    unsafe { l_Lake_instReprDate_repr___redArg(d) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprDate_repr___boxed(d: Obj, prec: Obj) -> Obj {
    unsafe {
        let r = l_Lake_instReprDate_repr___redArg(d);
        lean_dec(prec);
        r
    }
}

macro_rules! aliases {
    ($($name:ident),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub static mut $name: SyncPtr = SyncPtr::boxed(0);
        )*
        fn alias_addresses() -> Vec<*const ()> {
            vec![$(&raw const $name as *const ()),*]
        }
    };
}

aliases!(
    l_Lake_instInhabitedDate_default,
    l_Lake_instInhabitedDate,
    l_Lake_instOrdDate,
    l_Lake_instReprDate,
    l_Lake_Date_instMin,
    l_Lake_Date_instMax,
    l_Lake_Date_instFromJson,
    l_Lake_Date_instToString,
    l_Lake_Date_instToJson,
);

/// The `LT`/`LE` instances (`ltOfOrd`, `leOfOrd`: propositions, erased), set at initialization.
#[unsafe(no_mangle)]
pub static mut l_Lake_Date_instLT: Obj = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lake_Date_instLE: Obj = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Util_Date, meta_initialize_Lake_Util_Date, initialize_Lake_Util_Date;
    imports: [
        Init_Data_Ord_Basic: runtime_initialize_Init_Data_Ord_Basic, initialize_Init_Data_Ord_Basic,
        Lean_Data_Json: runtime_initialize_Lean_Data_Json, initialize_Lean_Data_Json,
        Lake_Util_String: runtime_initialize_Lake_Util_String, initialize_Lake_Util_String,
        Init_Data_String_Search: runtime_initialize_Init_Data_String_Search, initialize_Init_Data_String_Search,
        Init_Data_Iterators_Consumers_Collect: runtime_initialize_Init_Data_Iterators_Consumers_Collect, initialize_Init_Data_Iterators_Consumers_Collect,
        Init_Data_ToString_Macro: runtime_initialize_Init_Data_ToString_Macro, initialize_Init_Data_ToString_Macro,
    ];
    globals: [l_Lake_Date_instLT, l_Lake_Date_instLE];
    aliases: [
        l_Lake_instInhabitedDate_default,
        l_Lake_instInhabitedDate,
        l_Lake_instOrdDate,
        l_Lake_instReprDate,
        l_Lake_Date_instMin,
        l_Lake_Date_instMax,
        l_Lake_Date_instFromJson,
        l_Lake_Date_instToString,
        l_Lake_Date_instToJson,
    ];
    runtime: |_| unsafe {
        port::without_heartbeat_budget(MODULE);
        l_Lake_Date_instLT = lean_box(0);
        l_Lake_Date_instLE = lean_box(0);
        None
    };
    meta: |_| None;
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = alias_addresses();
    v.extend([
        l_Lake_Date_maxDay as *const (),
        l_Lake_Date_maxDay___boxed as *const (),
        l_Lake_Date_ofValid_x3f as *const (),
        l_Lake_Date_ofString_x3f as *const (),
        l_Lake_Date_toString as *const (),
        l_Lake_Date_toJson as *const (),
        l_Lake_Date_fromJson_x3f as *const (),
        l_Lake_instOrdDate_ord as *const (),
        l_Lake_instOrdDate_ord___boxed as *const (),
        l_Lake_instDecidableEqDate_decEq as *const (),
        l_Lake_instDecidableEqDate_decEq___boxed as *const (),
        l_Lake_instDecidableEqDate as *const (),
        l_Lake_instDecidableEqDate___boxed as *const (),
        l_Lake_instReprDate_repr___redArg as *const (),
        l_Lake_instReprDate_repr as *const (),
        l_Lake_instReprDate_repr___boxed as *const (),
        &raw const l_Lake_Date_instLT as *const (),
        &raw const l_Lake_Date_instLE as *const (),
        runtime_initialize_Lake_Util_Date as *const (),
        meta_initialize_Lake_Util_Date as *const (),
        initialize_Lake_Util_Date as *const (),
    ]);
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn days_and_validity() {
        assert_eq!(max_day(2024, 2), 29);
        assert_eq!(max_day(1900, 2), 28);
        assert_eq!(max_day(2000, 2), 29);
        assert_eq!(
            (1..=12).map(|m| max_day(2023, m)).collect::<Vec<_>>(),
            [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
        );
        assert!(
            valid(2026, 12, 31) && !valid(2026, 13, 1) && !valid(2026, 4, 31) && !valid(2026, 1, 0)
        );
    }
}
