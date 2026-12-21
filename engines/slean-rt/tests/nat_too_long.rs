//! A number of more words than its object's length field counts ends the process, as in Lean
//! (spec 010 FR66).

use lean_obj::Nat;
use slean_rt::nat as n;
use slean_rt_core::nat::mpz_len;
use std::process::{Command, Output};

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
}

/// Runs `test` of this binary again as a child whose environment names `case`.
fn child(test: &str, case: &str) -> Output {
    Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--include-ignored", "--nocapture"])
        .env("SLEAN_NAT_TOO_LONG", case)
        .output()
        .unwrap()
}

/// The child stopped with the runtime's message and status, and printed no number.
fn assert_stopped(out: &Output, case: &str) {
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert_eq!(out.status.code(), Some(1), "{case}: {stdout}{stderr}");
    assert!(
        stderr.contains("INTERNAL PANIC: a number of more than 2^31 - 1 64-bit words"),
        "{case}: {stderr}"
    );
    assert!(!stdout.contains("a number:"), "{case}: {stdout}");
}

/// spec 010 FR66: 2^31 - 1 words is the longest number; 2^31 words end the process, whether the
/// length is an object's or that of a result refused before it is computed (a power, which would
/// take days and end as a number cut to 32 bits of its length).
#[test]
fn a_number_of_2_to_the_31_words_ends_the_process() {
    const TEST: &str = "a_number_of_2_to_the_31_words_ends_the_process";
    let big = || Nat::from_limbs(&[0, 1]);
    match std::env::var("SLEAN_NAT_TOO_LONG").as_deref() {
        Ok("length") => println!("a number: {}", mpz_len(1 << 31)),
        Ok("pow") => {
            let r = n::pow(&big(), &Nat::small(u32::MAX as usize));
            println!("a number: {}", n::size_in_bytes(&r));
        }
        // 2^((2^31 - 1) · 64) is the least number of 2^31 words
        Ok("least") => {
            let r = n::pow(&Nat::from_limbs(&[0, 1 << 63]), &Nat::small(1_082_196_484));
            println!("a number: {}", n::size_in_bytes(&r));
        }
        _ => {
            assert_eq!(mpz_len(0), 0);
            assert_eq!(mpz_len((1 << 31) - 1), i32::MAX);
            for case in ["length", "pow", "least"] {
                assert_stopped(&child(TEST, case), case);
            }
        }
    }
}

/// spec 010 FR66, by hand (it needs 50 GiB and a minute and a half): 1 shifted left by 2^32 - 1
/// bits over and over is the number it should be while it has at most 2^31 - 1 words, 31 times,
/// and the 32nd shift, to 2^31 words, ends the process, as it does in Lean v4.36.0 (by `SIGFPE`).
/// Red before: the 32nd shift gave a number, and the 33rd one whose log2 was 133,143,986,111, less
/// than the 32nd's.
#[test]
#[ignore = "needs 50 GiB of memory"]
fn shifting_past_2_to_the_31_words_ends_the_process() {
    const TEST: &str = "shifting_past_2_to_the_31_words_ends_the_process";
    if std::env::var_os("SLEAN_NAT_TOO_LONG").is_some() {
        let by = Nat::small(u32::MAX as usize);
        let mut x = Nat::small(1);
        for i in 1..=31 {
            x = n::shiftl(&x, &by);
            assert_eq!(n::log2(&x).to_small(), Some(i * u32::MAX as usize));
        }
        println!("31 shifts");
        x = n::shiftl(&x, &by);
        println!("a number: {}", n::size_in_bytes(&x));
        return;
    }
    let out = child(TEST, "shift");
    assert_stopped(&out, "shift");
    assert!(String::from_utf8_lossy(&out.stdout).contains("31 shifts"));
}
