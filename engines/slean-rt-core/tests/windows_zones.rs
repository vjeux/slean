//! Windows' time zones (spec 035 FR11): this binary links slean-rt-core, which asks the ICU that Windows brings.
#![cfg(all(windows, feature = "abi"))]

use slean_rt_core::frame::Owned;
use slean_rt_core::io::{lean_get_windows_local_timezone_id_at, lean_windows_get_next_transition};
use slean_rt_core::lean::*;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

/// The answer of an `IO` function, released, as `read` makes a text of its value; an `IO.Error`'s own text.
///
/// # Safety
/// `r` is an owned `IO` result, whose value `read` reads by its type, and whose error is `IO.Error.invalidArgument` without a file.
unsafe fn said(r: *mut lean_object, read: impl FnOnce(*mut lean_object) -> String) -> String {
    // SAFETY: the caller's.
    unsafe {
        let said = match lean_io_result_is_ok(r) {
            true => read(lean_io_result_get_value(r)),
            false => format!(
                "error: {}",
                text(lean_ctor_get(lean_io_result_get_error(r), 1))
            ),
        };
        lean_dec(r);
        said
    }
}

/// # Safety
/// `s` is a live `String`.
unsafe fn text(s: *mut lean_object) -> String {
    // SAFETY: the caller's: its bytes end with a 0.
    let s = unsafe { std::ffi::CStr::from_ptr(lean_string_cstr(s).cast()) };
    s.to_str().expect("UTF-8").to_string()
}

/// What `getNextTransition zone at now` gives: when, then the zone that holds at `at`: the offset in seconds, its name and its
/// abbreviation, and whether it's summer time.
fn next(zone: &str, at: i64, now: bool) -> String {
    let zone = Owned::string(zone.as_bytes());
    // SAFETY: a string lent for the call; the answer is an `Option (Int64 × TimeZone)`, or `invalidArgument`.
    unsafe {
        let zone = zone.into_raw();
        let r = lean_windows_get_next_transition(zone, at as u64, u8::from(now));
        lean_dec(zone);
        said(r, |v| {
            if lean_is_scalar(v) {
                return "none".into();
            }
            let pair = lean_ctor_get(v, 0);
            let (time, zone) = (lean_ctor_get(pair, 0), lean_ctor_get(pair, 1));
            let offset = lean_scalar_to_int64(lean_ctor_get(zone, 0));
            let (name, short) = (text(lean_ctor_get(zone, 1)), text(lean_ctor_get(zone, 2)));
            let summer = lean_ctor_get_uint8(zone, 24) != 0;
            format!(
                "{} {offset} {name}, {short}, {summer}",
                lean_unbox_uint64(time) as i64
            )
        })
    }
}

/// spec 035 FR11: when the clocks of a zone change next, and the zone at the time that was asked, one second before a change, at it
/// and after it; a zone without summer time; and a name that's no zone, or too long for one. The times are by the calendar: in
/// 2024 New York's clocks went forward on March 10, at 7:00 UTC, and back on November 3, at 6:00; Berlin's on March 31, at 1:00.
/// (Lean's language server asks for the local time as it starts, and ended there: both functions said that they are for
/// Windows only.)
#[test]
fn the_clocks_change_when_windows_says() {
    // SAFETY: once per process: the runtime's handle class and default streams.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let new_york = "America/New_York";
    let winter = "-18000 Eastern Standard Time, EST, false";
    let summer = "-14400 Eastern Daylight Time, EDT, true";
    assert_eq!(
        next(new_york, 1_710_053_999, false),
        format!("1710054000 {winter}")
    );
    assert_eq!(
        next(new_york, 1_710_054_000, false),
        format!("1730613600 {summer}")
    );
    assert_eq!(
        next(new_york, 1_730_613_599, false),
        format!("1730613600 {summer}")
    );
    let berlin = next("Europe/Berlin", 1_711_846_799, false);
    assert!(berlin.starts_with("1711846800 3600 "), "{berlin}");
    assert_eq!(next("Asia/Tokyo", 0, false), "none");
    let tokyo = next("Asia/Tokyo", 0, true);
    assert_eq!(tokyo, "0 32400 Japan Standard Time, GMT+9, false");
    // (ICU takes what it doesn't know for GMT, so Lean has no error for it)
    let nowhere = next("Nowhere/Nothing", 0, true);
    assert!(nowhere.starts_with("0 0 "), "{nowhere}");
    assert_eq!(next("Nowhere/Nothing", 0, false), "none");
    assert_eq!(
        next(&"x".repeat(257), 0, false),
        "error: failed to read identifier"
    );
    // SAFETY: the answer is a `String`, or `invalidArgument`.
    let here = unsafe { said(lean_get_windows_local_timezone_id_at(0), |v| text(v)) };
    assert!(!here.is_empty() && !here.starts_with("error: "), "{here}");
}
