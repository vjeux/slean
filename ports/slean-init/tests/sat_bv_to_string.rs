//! spec 002 FR29: slean-init's `toString`s of bv_decide's expressions (Std/Tactic/BVDecide/Bitblast/
//! BVExpr/Basic.lean and BoolExpr/Basic.lean, `BitVec`'s `toString` from Init/Data/BitVec/Basic.lean)
//! print what stock Lean v4.33.1's compiled code prints: every `BVExpr`, `BVUnOp`, `BVBinOp`,
//! `BVBinPred`, `BVPred`, `Gate` and `BoolExpr` constructor, and `BitVec` constants padded to their
//! width's hexadecimal digits (a value past 64 bits included). Stock Lean (`$LEAN_SYSROOT`, skipped
//! without it) prints the same expressions in one `lean --run`. The objects are built here by their
//! constructors' layouts: lean-types' constructors would call Std's compiled `_override`s, which
//! this test binary does not link (their cached hash is not printed).

use lean_obj::{Nat, Obj, Value};
use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVLogicalExpr, bv_logical_expr_to_string,
};
use std::path::PathBuf;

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

fn sysroot() -> Option<PathBuf> {
    let Some(root) = std::env::var_os("LEAN_SYSROOT").map(PathBuf::from) else {
        eprintln!("skipped: no LEAN_SYSROOT (Lean v4.33.1's toolchain)");
        return None;
    };
    let out = std::process::Command::new(root.join("bin/lean"))
        .arg("--version")
        .output()
        .ok()?;
    if !String::from_utf8_lossy(&out.stdout).contains("version 4.33.1,") {
        eprintln!("skipped: LEAN_SYSROOT is not Lean v4.33.1");
        return None;
    }
    Some(root)
}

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
// `BVPred` and `BoolExpr`.
fn pbin(w: u64, l: Obj, op: u8, r: Obj) -> Obj {
    ctor(0, [n(w), l, r], &[], &[op])
}
fn lsb(w: u64, e: Obj, idx: u64) -> Obj {
    ctor(1, [n(w), e, n(idx)], &[], &[])
}
fn lit(p: Obj) -> Obj {
    ctor(0, [p], &[], &[])
}
fn bconst(b: bool) -> Obj {
    ctor(1, [], &[], &[b as u8])
}
fn bnot(e: Obj) -> Obj {
    ctor(2, [e], &[], &[])
}
fn gate(g: u8, a: Obj, b: Obj) -> Obj {
    ctor(3, [a, b], &[], &[g])
}
fn ite(d: Obj, a: Obj, b: Obj) -> Obj {
    ctor(4, [d, a, b], &[], &[])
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
    let Some(root) = sysroot() else { return };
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

def main : IO Unit := do
  for b in bits do
    IO.println s!"{hash b} {toString b} {decide (b = b)} {decide (b = { var := 3, w := 8, idx := 7 })}"
"#;

/// spec 002 FR29: `BVBit`'s derived `Hashable` and `DecidableEq`, and `BVBit`'s `ToString` answer
/// as stock Lean v4.33.1's compiled instances do.
#[test]
fn bv_bit_instances_answer_as_lean_s() {
    use lean_types::init::prelude::{Fin, FinApi};
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, BVBitApi};
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
        bv_bit_eq, bv_bit_hash, bv_bit_to_string,
    };
    let Some(root) = sysroot() else { return };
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
    let Some(root) = sysroot() else { return };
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
