//! An input slean's checker cannot hold gets no verdict (spec 028 FR3): `native_decide` could prove
//! something of any answer.

use lean_obj::{LString, Nat, Obj, Value as _};
use slean_sat_lean::bitblast::{BVLogicalExpr, verify_bv_expr};

/// The first bit of a variable of `w` bits, whose index is past 32 bits: its objects by their layout, as Std's
/// constructors are not linked here (`BVExpr.var` and `BVLogicalExpr.literal`, their cached hashes 0;
/// `BVPred.getLsbD`).
fn first_bit(w: u64) -> BVLogicalExpr {
    let n = |v: u64| Nat::from_u64(v).into_obj();
    let var = Obj::new_ctor(0, [n(w), n(1 << 40)], 8).u64(0, 0).finish();
    let bit = Obj::new_ctor(1, [n(w), var, n(0)], 0).finish();
    BVLogicalExpr::from_obj(Obj::new_ctor(0, [bit], 8).u64(0, 0).finish())
}

/// spec 028 FR3: a vector of more than 2^32 bits ends the process as running out of memory does, on any
/// thread and whoever catches what the call throws; one that can be held has Lean's answer.
#[test]
fn a_vector_too_long_to_hold_ends_the_process() {
    let cert = || LString::new("2 0 1 0\n");
    if let Ok(how) = std::env::var("SLEAN_SAT_CHILD") {
        let ask = move || verify_bv_expr(first_bit((1 << 32) + 1), cert());
        let answer = match &*how {
            "caught" => std::panic::catch_unwind(ask),
            _ => std::thread::spawn(ask).join(),
        };
        // (not a panic either: it could be one that something turns into an answer)
        println!("went on with {:?}", answer.ok());
        std::process::exit(0);
    }
    assert!(!verify_bv_expr(first_bit(8), cert()));
    for how in ["caught", "on another thread"] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "a_vector_too_long_to_hold_ends_the_process"])
            .arg("--nocapture")
            .env("SLEAN_SAT_CHILD", how)
            .output()
            .unwrap();
        let [stdout, stderr] = [&out.stdout, &out.stderr].map(|o| String::from_utf8_lossy(o));
        assert_eq!(out.status.code(), Some(1), "{how}: {stdout}{stderr}");
        assert!(!stdout.contains("went on"), "{how}: {stdout}");
        assert!(stderr.contains("INTERNAL PANIC: out of memory"), "{stderr}");
    }
}
