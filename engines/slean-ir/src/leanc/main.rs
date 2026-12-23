//! `leanc` as an executable of its own (see the library, [`slean_leanc`]); the toolchain's
//! `bin/leanc` is the multi-call `lean` started as `leanc` (spec 004 FR26).

#![forbid(unsafe_code)]

fn main() -> std::process::ExitCode {
    // (fits: `Leanc.main`'s result is a `UInt8`)
    std::process::ExitCode::from(slean_ir::leanc::main() as u8)
}
