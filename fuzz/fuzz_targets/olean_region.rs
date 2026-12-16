//! `slean_fuzz::targets::olean_region` under libFuzzer.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let _ = slean_fuzz::targets::olean_region(data);
});
