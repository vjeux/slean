//! `slean_fuzz::targets::regions_archive` under libFuzzer, in a scratch directory of the process's own.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let dir =
        std::env::temp_dir().join(format!("slean-fuzz-regions_archive-{}", std::process::id()));
    let _ = slean_fuzz::targets::regions_archive(data, &dir);
});
