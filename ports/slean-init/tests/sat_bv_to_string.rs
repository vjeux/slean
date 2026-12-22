//! spec 002 FR29: slean-init's `toString`s of bv_decide's expressions (Std/Tactic/BVDecide/Bitblast/
<<<<<<< branch
//! BVExpr/Basic.lean, `BitVec`'s `toString` from Init/Data/BitVec/Basic.lean) print what stock Lean
//! v4.37.0's compiled code prints: every `BVExpr`, `BVUnOp`, `BVBinOp`, `BVBinPred`, `BVPred`,
//! `Gate` and `BVLogicalExpr` constructor, and `BitVec` constants padded to their width's
//! hexadecimal digits (a value past 64 bits included). Stock Lean (`$LEAN_SYSROOT`, skipped without
//! it) prints the same expressions in one `lean --run`. The objects are built here by their
//! constructors' layouts, their cached `hashCode` 0 (not printed); `BVLogicalExpr`'s computed
//! `hashCode` and `decEq`, by slean-init's `_override` constructors, have a test of their own.
||||||| base
//! BVExpr/Basic.lean and BoolExpr/Basic.lean, `BitVec`'s `toString` from Init/Data/BitVec/Basic.lean)
//! print what stock Lean v4.36.0's compiled code prints: every `BVExpr`, `BVUnOp`, `BVBinOp`,
//! `BVBinPred`, `BVPred`, `Gate` and `BoolExpr` constructor, and `BitVec` constants padded to their
//! width's hexadecimal digits (a value past 64 bits included). Stock Lean (`$LEAN_SYSROOT`, skipped
//! without it) prints the same expressions in one `lean --run`. The objects are built here by their
//! constructors' layouts: lean-types' constructors would call Std's compiled `_override`s, which
//! this test binary does not link (their cached hash is not printed).
=======
//! BVExpr/Basic.lean and BoolExpr/Basic.lean, `BitVec`'s `toString` from Init/Data/BitVec/Basic.lean)
//! print what stock Lean v4.36.0's compiled code prints: every `BVExpr`, `BVUnOp`, `BVBinOp`,
//! `BVBinPred`, `BVPred`, `Gate` and `BoolExpr` constructor, and `BitVec` constants padded to their
//! width's hexadecimal digits (a value past 64 bits included). Stock Lean (spec 004 FR71) prints the same expressions in one `lean --run`. The objects are built here by their
//! constructors' layouts: lean-types' constructors would call Std's compiled `_override`s, which
//! this test binary does not link (their cached hash is not printed).
>>>>>>> main

use lean_obj::{Nat, Obj, Value};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVLogicalExpr, BVLogicalExprApi as _,
};
<<<<<<< branch
use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::bv_logical_expr_to_string;
use std::path::PathBuf;
||||||| base
use std::path::PathBuf;
=======
>>>>>>> main

const DRIVER: &str = r#"import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
open Std.Tactic.BVDecide

def x : BVExpr 8 := .var 0
def y : BVExpr 8 := .var 1
def k : BVExpr 8 := .const 5#8
def big : BVExpr 80 := .const 0x1234567890abcdef12345#80

def exprs : List BVLogicalExpr := [
  .literal (.bin x .eq k),
  .literal (.bin (.bin x .and y) .ult (.bin x .or y)),
  .literal (.bin (.bin x .xor y) .eq (.bin x .add y)),
  .literal (.bin (.bin x .mul y) .eq (.bin (.bin x .udiv y) .umod k)),
  .literal (.bin (.un .not x) .eq (.un (.rotateLeft 3) x)),
  .literal (.bin (.un (.rotateRight 2) x) .eq (.un (.arithShiftRightConst 1) x)),
  .literal (.bin (.un .reverse x) .eq (.un .clz (.un .cpop x))),
  .literal (.getLsbD (.extract 2 4 x) 3),
  .literal (.bin (.append x y rfl : BVExpr 16) .eq (.replicate 2 x rfl)),
  .literal (.bin (.shiftLeft x y) .eq (.shiftRight x (.var 2 : BVExpr 3))),
  .literal (.bin (.arithShiftRight x y) .ult (.extract 0 8 big)),
  .const true,
  .not (.const false),
  .gate .and (.literal (.bin x .eq y)) (.gate .xor (.const true) (.gate .beq (.const false) (.gate .or (.const true) (.const false)))),
  .ite (.literal (.getLsbD big 79)) (.literal (.bin (.const 0#12 : BVExpr 12) .eq (.const 255#12))) (.literal (.bin (.const 0#0 : BVExpr 0) .eq (.const 0#0)))
]

def main : IO Unit := do
  for e in exprs do
    IO.println (toString e)
"#;

<<<<<<< branch
fn sysroot() -> Option<PathBuf> {
    let Some(root) = std::env::var_os("LEAN_SYSROOT").map(PathBuf::from) else {
        eprintln!("skipped: no LEAN_SYSROOT (Lean v4.37.0's toolchain)");
        return None;
    };
    let out = std::process::Command::new(root.join("bin/lean"))
        .arg("--version")
        .output()
        .ok()?;
    if !String::from_utf8_lossy(&out.stdout).contains("version 4.37.0,") {
        eprintln!("skipped: LEAN_SYSROOT is not Lean v4.37.0");
        return None;
    }
    Some(root)
}

||||||| base
fn sysroot() -> Option<PathBuf> {
    let Some(root) = std::env::var_os("LEAN_SYSROOT").map(PathBuf::from) else {
        eprintln!("skipped: no LEAN_SYSROOT (Lean v4.36.0's toolchain)");
        return None;
    };
    let out = std::process::Command::new(root.join("bin/lean"))
        .arg("--version")
        .output()
        .ok()?;
    if !String::from_utf8_lossy(&out.stdout).contains("version 4.36.0,") {
        eprintln!("skipped: LEAN_SYSROOT is not Lean v4.36.0");
        return None;
    }
    Some(root)
}

=======
>>>>>>> main
fn n(v: u64) -> Obj {
    Nat::from_u64(v).into_obj()
}

/// A constructor object: its object fields, then its scalar bytes (`u64`s first, then `u8`s, as
/// Lean lays them out).
fn ctor<const N: usize>(tag: u8, fields: [Obj; N], u64s: &[u64], u8s: &[u8]) -> Obj {
    let mut c = Obj::new_ctor(tag, fields, 8 * u64s.len() + u8s.len());
    for (i, v) in u64s.iter().enumerate() {
        c = c.u64(8 * i, *v);
    }
    for (i, v) in u8s.iter().enumerate() {
        c = c.u8(8 * u64s.len() + i, *v);
    }
    c.finish()
}

// `BVExpr`'s constructors: the indices and fields, then the cached `hashCode` (not printed: 0).
fn var(w: u64, idx: u64) -> Obj {
    ctor(0, [n(w), n(idx)], &[0], &[])
}
fn konst(w: u64, val: Obj) -> Obj {
    ctor(1, [n(w), val], &[0], &[])
}
fn extract(w: u64, start: u64, len: u64, e: Obj) -> Obj {
    ctor(2, [n(w), n(start), n(len), e], &[0], &[])
}
fn bin(w: u64, l: Obj, op: u8, r: Obj) -> Obj {
    ctor(3, [n(w), l, r], &[0], &[op])
}
fn un(w: u64, op: Obj, e: Obj) -> Obj {
    ctor(4, [n(w), op, e], &[0], &[])
}
fn append(l: u64, r: u64, w: u64, a: Obj, b: Obj) -> Obj {
    ctor(5, [n(l), n(r), n(w), a, b], &[0], &[])
}
fn replicate(w: u64, w2: u64, k: u64, e: Obj) -> Obj {
    ctor(6, [n(w), n(w2), n(k), e], &[0], &[])
}
fn shift(tag: u8, m: u64, k: u64, a: Obj, b: Obj) -> Obj {
    ctor(tag, [n(m), n(k), a, b], &[0], &[])
}
// `BVUnOp`: the fieldless ones boxed.
fn rot(tag: u8, k: u64) -> Obj {
    ctor(tag, [n(k)], &[], &[])
}
// `BVPred`, and `BVLogicalExpr` (the cached `hashCode` first among its scalars).
fn pbin(w: u64, l: Obj, op: u8, r: Obj) -> Obj {
    ctor(0, [n(w), l, r], &[], &[op])
}
fn lsb(w: u64, e: Obj, idx: u64) -> Obj {
    ctor(1, [n(w), e, n(idx)], &[], &[])
}
fn lit(p: Obj) -> Obj {
    ctor(0, [p], &[0], &[])
}
fn bconst(b: bool) -> Obj {
    ctor(1, [], &[0], &[b as u8])
}
fn bnot(e: Obj) -> Obj {
    ctor(2, [e], &[0], &[])
}
fn gate(g: u8, a: Obj, b: Obj) -> Obj {
    ctor(3, [a, b], &[0], &[g])
}
fn ite(d: Obj, a: Obj, b: Obj) -> Obj {
    ctor(4, [d, a, b], &[0], &[])
}

/// The driver's expressions, built by their layouts.
fn exprs() -> Vec<Obj> {
    let x = || var(8, 0);
    let y = || var(8, 1);
    let k = || konst(8, n(5));
    // `0x1234567890abcdef12345#80` is that number mod 2^80: 0x2345 << 64 | 0x67890abcdef12345.
    let big = || {
        konst(
            80,
            Nat::from_limbs(&[0x6789_0abc_def1_2345, 0x2345]).into_obj(),
        )
    };
    let (and, or, xor, add, mul, udiv, umod) = (0, 1, 2, 3, 4, 5, 6);
    let (eq, ult) = (0, 1);
    vec![
        lit(pbin(8, x(), eq, k())),
        lit(pbin(8, bin(8, x(), and, y()), ult, bin(8, x(), or, y()))),
        lit(pbin(8, bin(8, x(), xor, y()), eq, bin(8, x(), add, y()))),
        lit(pbin(
            8,
            bin(8, x(), mul, y()),
            eq,
            bin(8, bin(8, x(), udiv, y()), umod, k()),
        )),
        lit(pbin(
            8,
            un(8, Obj::boxed(0), x()),
            eq,
            un(8, rot(1, 3), x()),
        )),
        lit(pbin(8, un(8, rot(2, 2), x()), eq, un(8, rot(3, 1), x()))),
        lit(pbin(
            8,
            un(8, Obj::boxed(4), x()),
            eq,
            un(8, Obj::boxed(5), un(8, Obj::boxed(6), x())),
        )),
        lit(lsb(4, extract(8, 2, 4, x()), 3)),
        lit(pbin(
            16,
            append(8, 8, 16, x(), y()),
            eq,
            replicate(8, 16, 2, x()),
        )),
        lit(pbin(
            8,
            shift(7, 8, 8, x(), y()),
            eq,
            shift(8, 8, 3, x(), var(3, 2)),
        )),
        lit(pbin(
            8,
            shift(9, 8, 8, x(), y()),
            ult,
            extract(80, 0, 8, big()),
        )),
        bconst(true),
        bnot(bconst(false)),
        gate(
            0,
            lit(pbin(8, x(), eq, y())),
            gate(
                1,
                bconst(true),
                gate(2, bconst(false), gate(3, bconst(true), bconst(false))),
            ),
        ),
        ite(
            lit(lsb(80, big(), 79)),
            lit(pbin(12, konst(12, n(0)), eq, konst(12, n(255)))),
            lit(pbin(0, konst(0, n(0)), eq, konst(0, n(0)))),
        ),
    ]
}

/// spec 002 FR29: the Rust `toString`s print every expression as stock Lean's compiled code does.
#[test]
fn bv_logical_exprs_print_as_lean_prints_them() {
    let Some(root) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-bv-to-string-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Driver.lean"), DRIVER).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .args(["--run", "Driver.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = String::from_utf8(out.stdout).unwrap();
    let ours: Vec<String> = exprs()
        .iter()
        .map(|e| bv_logical_expr_to_string(<BVLogicalExpr as Value>::cast_ref(e)))
        .collect();
    let lean: Vec<&str> = lean.lines().collect();
    assert_eq!(lean.len(), ours.len(), "{lean:?}");
    for (l, o) in lean.iter().zip(&ours) {
        assert_eq!(l, o);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const INSTANCES: &str = r#"import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
open Std.Tactic.BVDecide

def bits : List BVBit := [
  { var := 0, w := 1, idx := 0 }, { var := 3, w := 8, idx := 7 },
  { var := 18446744073709551617, w := 70, idx := 69 }, { var := 5, w := 2^64 + 3, idx := ⟨2^64 + 1, by decide⟩ }
]

def packed : List BVExpr.PackedBitVec := [
  ⟨0#0⟩, ⟨255#8⟩, ⟨0xffffffffffffffff#64⟩, ⟨BitVec.ofNat 65 (2^64 + 7)⟩,
  ⟨BitVec.ofNat 128 (2^127 + 2^64 + 9)⟩, ⟨BitVec.ofNat 200 (2^199 + 2^130 + 11)⟩,
  ⟨BitVec.ofNat 200 (2^64 + 7)⟩
]

def main : IO Unit := do
  for b in bits do
    IO.println s!"{hash b} {toString b} {decide (b = b)} {decide (b = { var := 3, w := 8, idx := 7 })}"
  for p in packed do
    IO.println s!"{hash p} {decide (p = p)} {decide (p = ⟨255#8⟩)}"
"#;

/// spec 002 FR29: `BVBit`'s and `PackedBitVec`'s derived `Hashable` and `DecidableEq`, `BVBit`'s
/// `ToString` and `BitVec.hash` (values and widths past 64 bits, across several words) answer as
/// stock Lean's compiled instances do.
#[test]
fn bv_bit_and_packed_bit_vec_instances_answer_as_lean_s() {
    use lean_types::init::prelude::{BitVec, BitVecApi, Fin, FinApi};
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
        BVBit, BVBitApi, PackedBitVec, PackedBitVecApi,
    };
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
        bv_bit_eq, bv_bit_hash, bv_bit_to_string, packed_bit_vec_eq, packed_bit_vec_hash,
    };
    let Some(root) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-bv-instances-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Instances.lean"), INSTANCES).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .args(["--run", "Instances.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = String::from_utf8(out.stdout).unwrap();
    let big = |limbs: &[u64]| Nat::from_limbs(limbs);
    let bit = |var: Nat, w: Nat, idx: Nat| BVBit::mk(var, w, Fin::mk(idx));
    let bits = [
        bit(Nat::from_u64(0), Nat::from_u64(1), Nat::from_u64(0)),
        bit(Nat::from_u64(3), Nat::from_u64(8), Nat::from_u64(7)),
        bit(big(&[1, 1]), Nat::from_u64(70), Nat::from_u64(69)),
        bit(Nat::from_u64(5), big(&[3, 1]), big(&[1, 1])),
    ];
    let probe = bit(Nat::from_u64(3), Nat::from_u64(8), Nat::from_u64(7));
    let pv =
        |w: u64, limbs: &[u64]| PackedBitVec::mk(Nat::from_u64(w), BitVec::mk(Fin::mk(big(limbs))));
    let packed = [
        pv(0, &[0]),
        pv(8, &[255]),
        pv(64, &[u64::MAX]),
        pv(65, &[7, 1]),
        pv(128, &[9, (1 << 63) | 1]),
        pv(200, &[11, 0, 1 << 2, 1 << 7]),
        pv(200, &[7, 1]),
    ];
    let probe_p = pv(8, &[255]);
    let mut ours = Vec::new();
    for b in &bits {
        ours.push(format!(
            "{} {} {} {}",
            bv_bit_hash(b),
            bv_bit_to_string(b),
            bv_bit_eq(b, b),
            bv_bit_eq(b, &probe)
        ));
    }
    for p in &packed {
        ours.push(format!(
            "{} {} {}",
            packed_bit_vec_hash(p),
            packed_bit_vec_eq(p, p),
            packed_bit_vec_eq(p, &probe_p)
        ));
    }
    let lean: Vec<&str> = lean.lines().collect();
    assert_eq!(lean.len(), ours.len(), "{lean:?}");
    for (i, (l, o)) in lean.iter().zip(&ours).enumerate() {
        assert_eq!(l, o, "line {i}: lean {lean:?}, ours {ours:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const EVAL: &str = r#"import Std.Tactic.BVDecide.Bitblast.EfficientEval
open Std.Tactic.BVDecide

def assign : Nat → BVExpr.PackedBitVec
  | 0 => ⟨0xa5#8⟩ | 1 => ⟨0x3c#8⟩ | 2 => ⟨0#8⟩ | 3 => ⟨0xbeef#16⟩
  | 4 => ⟨BitVec.ofNat 70 (2^69 + 2^64 + 12345)⟩ | 5 => ⟨BitVec.ofNat 70 (2^65 + 7)⟩
  | _ => ⟨0#8⟩

def x : BVExpr 8 := .var 0
def y : BVExpr 8 := .var 1
def z : BVExpr 8 := .var 2
def u : BVExpr 70 := .var 4
def v : BVExpr 70 := .var 5

def es : List ((w : Nat) × BVExpr w) := [
  ⟨8, .bin x .and y⟩, ⟨8, .bin x .or y⟩, ⟨8, .bin x .xor y⟩, ⟨8, .bin x .add y⟩,
  ⟨8, .bin x .mul y⟩, ⟨8, .bin x .udiv y⟩, ⟨8, .bin x .umod y⟩, ⟨8, .bin x .udiv z⟩,
  ⟨8, .bin x .umod z⟩, ⟨8, .un .not x⟩, ⟨8, .un (.rotateLeft 3) x⟩, ⟨8, .un (.rotateLeft 11) x⟩,
  ⟨8, .un (.rotateRight 5) x⟩, ⟨8, .un (.arithShiftRightConst 3) x⟩,
  ⟨8, .un (.arithShiftRightConst 2) y⟩, ⟨8, .un .reverse x⟩, ⟨8, .un .clz y⟩, ⟨8, .un .clz z⟩,
  ⟨8, .un .cpop x⟩, ⟨4, .extract 2 4 x⟩, ⟨16, .append x y rfl⟩, ⟨24, .replicate 3 x rfl⟩,
  ⟨8, .shiftLeft x (.const 3#3)⟩, ⟨8, .shiftLeft x (.const 9#4)⟩, ⟨8, .shiftRight x (.const 2#2)⟩,
  ⟨8, .arithShiftRight x (.const 9#4)⟩, ⟨8, .var 3⟩,
  ⟨70, .bin u .add v⟩, ⟨70, .bin u .mul v⟩, ⟨70, .un .not u⟩, ⟨70, .un (.rotateLeft 5) u⟩,
  ⟨70, .un (.arithShiftRightConst 66) u⟩, ⟨70, .un .reverse v⟩, ⟨70, .un .clz v⟩,
  ⟨70, .un .cpop u⟩, ⟨10, .extract 60 10 u⟩, ⟨70, .bin u .udiv v⟩, ⟨70, .bin u .umod v⟩
]

def ls : List BVLogicalExpr := [
  .literal (.bin x .eq y), .literal (.bin y .ult x), .literal (.getLsbD x 0),
  .not (.literal (.getLsbD x 1)),
  .gate .xor (.literal (.bin x .eq x)) (.gate .beq (.const false) (.literal (.getLsbD u 69))),
  .gate .or (.const false) (.gate .and (.literal (.bin u .ult v)) (.const true)),
  .ite (.literal (.getLsbD v 65)) (.literal (.bin (.bin u .add v) .eq u)) (.const true)
]

def main : IO Unit := do
  for e in es do
    IO.println (EfficientEval.BVExpr.evalEfficient assign e.2).toNat
  for e in ls do
    IO.println (EfficientEval.BVLogicalExpr.evalEfficient assign e)
"#;

/// spec 002 FR29: `BVExpr.evalEfficient` and `BVLogicalExpr.evalEfficient` compute what stock
/// Lean's compiled ones compute: every binary and unary operator (division and remainder by 0,
/// rotations past the width, arithmetic shifts of negative values, `clz` of 0), `extract`,
/// `append`, `replicate`, shifts by amounts past the width, a variable truncated to its use's width,
/// and widths past 64 bits; then every predicate and gate.
#[test]
fn efficient_evaluation_computes_what_lean_s_computes() {
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{BitVec, BitVecApi, Fin, FinApi};
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
        BVExpr, PackedBitVec, PackedBitVecApi,
    };
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::efficient_eval::{
        bv_expr_eval_efficient, bv_logical_eval_efficient,
    };
    let Some(root) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-bv-eval-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Eval.lean"), EVAL).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .args(["--run", "Eval.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = String::from_utf8(out.stdout).unwrap();
    let pv = |w: u64, limbs: &[u64]| {
        PackedBitVec::mk(
            Nat::from_u64(w),
            BitVec::mk(Fin::mk(Nat::from_limbs(limbs))),
        )
        .into_obj()
    };
    let assign = || {
        Closure::from_fn(1, move |args| {
            let i = Nat::cast_ref(&args[0]).to_u64().unwrap();
            match i {
                0 => pv(8, &[0xa5]),
                1 => pv(8, &[0x3c]),
                2 => pv(8, &[0]),
                3 => pv(16, &[0xbeef]),
                // 2^69 + 2^64 + 12345, 2^65 + 7.
                4 => pv(70, &[12345, (1 << 5) | 1]),
                5 => pv(70, &[7, 1 << 1]),
                _ => pv(8, &[0]),
            }
        })
        .into_obj()
    };
    let x = || var(8, 0);
    let y = || var(8, 1);
    let z = || var(8, 2);
    let u = || var(70, 4);
    let v = || var(70, 5);
    let c = |w: u64, val: u64| konst(w, n(val));
    let (and, or, xor, add, mul, udiv, umod) = (0, 1, 2, 3, 4, 5, 6);
    let (not, rev, clz, cpop) = (Obj::boxed(0), Obj::boxed(4), Obj::boxed(5), Obj::boxed(6));
    let es: Vec<(u64, Obj)> = vec![
        (8, bin(8, x(), and, y())),
        (8, bin(8, x(), or, y())),
        (8, bin(8, x(), xor, y())),
        (8, bin(8, x(), add, y())),
        (8, bin(8, x(), mul, y())),
        (8, bin(8, x(), udiv, y())),
        (8, bin(8, x(), umod, y())),
        (8, bin(8, x(), udiv, z())),
        (8, bin(8, x(), umod, z())),
        (8, un(8, not.clone(), x())),
        (8, un(8, rot(1, 3), x())),
        (8, un(8, rot(1, 11), x())),
        (8, un(8, rot(2, 5), x())),
        (8, un(8, rot(3, 3), x())),
        (8, un(8, rot(3, 2), y())),
        (8, un(8, rev.clone(), x())),
        (8, un(8, clz.clone(), y())),
        (8, un(8, clz.clone(), z())),
        (8, un(8, cpop.clone(), x())),
        (4, extract(8, 2, 4, x())),
        (16, append(8, 8, 16, x(), y())),
        (24, replicate(8, 24, 3, x())),
        (8, shift(7, 8, 3, x(), c(3, 3))),
        (8, shift(7, 8, 4, x(), c(4, 9))),
        (8, shift(8, 8, 2, x(), c(2, 2))),
        (8, shift(9, 8, 4, x(), c(4, 9))),
        (8, var(8, 3)),
        (70, bin(70, u(), add, v())),
        (70, bin(70, u(), mul, v())),
        (70, un(70, not.clone(), u())),
        (70, un(70, rot(1, 5), u())),
        (70, un(70, rot(3, 66), u())),
        (70, un(70, rev.clone(), v())),
        (70, un(70, clz.clone(), v())),
        (70, un(70, cpop.clone(), u())),
        (10, extract(70, 60, 10, u())),
        (70, bin(70, u(), udiv, v())),
        (70, bin(70, u(), umod, v())),
    ];
    let (eq, ult) = (0, 1);
    let ls: Vec<Obj> = vec![
        lit(pbin(8, x(), eq, y())),
        lit(pbin(8, y(), ult, x())),
        lit(lsb(8, x(), 0)),
        bnot(lit(lsb(8, x(), 1))),
        gate(
            1,
            lit(pbin(8, x(), eq, x())),
            gate(2, bconst(false), lit(lsb(70, u(), 69))),
        ),
        gate(
            3,
            bconst(false),
            gate(0, lit(pbin(70, u(), ult, v())), bconst(true)),
        ),
        ite(
            lit(lsb(70, v(), 65)),
            lit(pbin(70, bin(70, u(), add, v()), eq, u())),
            bconst(true),
        ),
    ];
    let mut ours: Vec<String> = es
        .iter()
        .map(|(w, e)| {
            bv_expr_eval_efficient(&Nat::from_u64(*w), assign(), BVExpr::cast_ref(e)).to_string()
        })
        .collect();
    ours.extend(
        ls.iter()
            .map(|e| bv_logical_eval_efficient(assign(), BVLogicalExpr::cast_ref(e)).to_string()),
    );
    let lean: Vec<&str> = lean.lines().collect();
    assert_eq!(lean.len(), ours.len(), "{lean:?}");
    for (i, (l, o)) in lean.iter().zip(&ours).enumerate() {
        assert_eq!(l, o, "line {i}: lean {lean:?}, ours {ours:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const AIG_EMPTY: &str = r#"import Std.Sat.AIG.Basic
open Std.Sat

def main : IO Unit := do
  let aig : AIG Nat := AIG.empty
  IO.println aig.decls.size
  IO.println (repr aig.decls[0]!)
  IO.println aig.cache.val.size
  IO.println aig.cache.val.inner.1.buckets.size
"#;

/// spec 002 FR29: `AIG.empty` is the AIG stock Lean's compiled one builds: one declaration, the
/// constant `false`, and an empty `Decl` cache with as many buckets.
#[test]
fn the_empty_aig_is_lean_s() {
    use lean_types::lean_std::sat::aig::basic::{AIGApi, DeclView};
    use slean_init::sat::lean_std::sat::aig::basic::aig_empty;
    let Some(root) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-aig-empty-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Empty.lean"), AIG_EMPTY).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .args(["--run", "Empty.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = String::from_utf8(out.stdout).unwrap();
    let aig = aig_empty::<Nat>();
    let decls = aig.decls();
    let first = match decls.get(0).expect("one declaration").view() {
        DeclView::False => "Std.Sat.AIG.Decl.false".to_string(),
        _ => "another declaration".to_string(),
    };
    let ours = format!(
        "{}\n{first}\n{}\n{}\n",
        decls.len(),
        slean_rt::containers::hash_map::raw::size(aig.cache()),
        slean_rt::containers::hash_map::raw::num_buckets(aig.cache())
    );
    assert_eq!(lean, ours);
    let _ = std::fs::remove_dir_all(&dir);
}

const LOGICAL_HASHES: &str = r#"import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
open Std.Tactic.BVDecide

def x : BVExpr 8 := .var 0
def y : BVExpr 8 := .var 1
def k : BVExpr 8 := .const 5#8
def big : BVExpr 80 := .const 0x1234567890abcdef12345#80

def exprs : List BVLogicalExpr := [
  .literal (.bin x .eq k),
  .literal (.bin x .eq k),
  .literal (.bin x .ult k),
  .literal (.getLsbD big 79),
  .const true,
  .const false,
  .not (.const false),
  .gate .and (.literal (.bin x .eq y)) (.const true),
  .gate .xor (.const true) (.const false),
  .gate .beq (.const false) (.literal (.bin x .ult k)),
  .gate .or (.not (.const true)) (.const false),
  .gate .or (.not (.const true)) (.const false),
  .ite (.literal (.getLsbD big 3)) (.const true) (.not (.literal (.bin x .eq k)))
]

def main : IO Unit := do
  for e in exprs do
    IO.println s!"{hash e} {exprs.map (fun f => decide (e = f))}"
"#;

/// The `LOGICAL_HASHES` driver's expressions, built by slean-init's `_override` constructors (each
/// one its own objects, so equal ones compare structurally).
fn logical_exprs() -> Vec<Obj> {
    use lean_types::init::prelude::BitVec;
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
        BVBinPred, BVExpr, BVPred, BVPredApi as _, Gate,
    };
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::computed as c;
    let nat = Nat::from_u64;
    let x = || c::var_override(nat(8), nat(0));
    let y = || c::var_override(nat(8), nat(1));
    let k = || c::const_override(nat(8), BitVec::from_obj(n(5)));
    let big = || {
        c::const_override(
            nat(80),
            BitVec::from_obj(Nat::from_limbs(&[0x6789_0abc_def1_2345, 0x2345]).into_obj()),
        )
    };
    let pbin = |l: BVExpr, op: BVBinPred, r: BVExpr| BVPred::bin(nat(8), l, op, r);
    let lit = c::logical_literal_override;
    let bconst = c::logical_const_override;
    let bnot = c::logical_not_override;
    let gate = c::logical_gate_override;
    vec![
        lit(pbin(x(), BVBinPred::Eq, k())),
        lit(pbin(x(), BVBinPred::Eq, k())),
        lit(pbin(x(), BVBinPred::Ult, k())),
        lit(BVPred::get_lsb_d(nat(80), big(), nat(79))),
        bconst(true),
        bconst(false),
        bnot(bconst(false)),
        gate(Gate::And, lit(pbin(x(), BVBinPred::Eq, y())), bconst(true)),
        gate(Gate::Xor, bconst(true), bconst(false)),
        gate(
            Gate::Beq,
            bconst(false),
            lit(pbin(x(), BVBinPred::Ult, k())),
        ),
        gate(Gate::Or, bnot(bconst(true)), bconst(false)),
        gate(Gate::Or, bnot(bconst(true)), bconst(false)),
        c::logical_ite_override(
            lit(BVPred::get_lsb_d(nat(80), big(), nat(3))),
            bconst(true),
            bnot(lit(pbin(x(), BVBinPred::Eq, k()))),
        ),
    ]
    .into_iter()
    .map(Value::into_obj)
    .collect()
}

/// spec 002 FR29: `BVLogicalExpr`'s constructors compute the `hashCode` stock Lean v4.37.0's
/// `_override`s store (`hash e`), and `decEq` decides equality as Lean's does, structurally equal
/// expressions built apart included.
#[test]
fn bv_logical_exprs_hash_and_compare_as_lean() {
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::bv_logical_expr_eq;
    let Some(root) = sysroot() else { return };
    let dir = std::env::temp_dir().join(format!("slean-bv-logical-hash-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Driver.lean"), LOGICAL_HASHES).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .args(["--run", "Driver.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = String::from_utf8(out.stdout).unwrap();
    let exprs = logical_exprs();
    let exprs: Vec<&BVLogicalExpr> = exprs
        .iter()
        .map(<BVLogicalExpr as Value>::cast_ref)
        .collect();
    let ours: Vec<String> = exprs
        .iter()
        .map(|e| {
            let eqs: Vec<&str> = exprs
                .iter()
                .map(|f| {
                    if bv_logical_expr_eq(e, f) {
                        "true"
                    } else {
                        "false"
                    }
                })
                .collect();
            format!("{} [{}]", e.hash_code(), eqs.join(", "))
        })
        .collect();
    let lean: Vec<&str> = lean.lines().collect();
    assert_eq!(lean.len(), ours.len(), "{lean:?}");
    for (l, o) in lean.iter().zip(&ours) {
        assert_eq!(l, o);
    }
    let _ = std::fs::remove_dir_all(&dir);
}
