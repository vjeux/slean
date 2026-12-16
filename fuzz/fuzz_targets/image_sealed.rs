//! `slean_fuzz::targets::image_sealed` under libFuzzer.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let _ = slean_fuzz::targets::image_sealed(data);
});
