//! `slean_fuzz::targets::store` under libFuzzer.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let _ = slean_fuzz::targets::store(data);
});
