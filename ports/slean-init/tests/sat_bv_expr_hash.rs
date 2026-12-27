//! spec 002 FR29: `Std.Tactic.BVDecide.BVExpr`'s constructors (their `_override`s, which compute the
//! computed field `hashCode`) build the objects stock Lean v4.37.0's compiled code does: every
//! constructor, nested, every `BVBinOp` and `BVUnOp`, constants up to 130 bits wide (`BitVec.hash`
//! over three words). Stock Lean (spec 004 FR71) prints each expression's
//! `hash` in one `lean --run`; the Rust ports build the same expressions, whose `hashCode` word
//! (scalar offset 0) must be the same.

use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::BitVec;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBinOp, BVExpr, BVUnOp};
use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::computed as c;

const DRIVER: &str = r#"import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
open Std.Tactic.BVDecide

axiom ax : False
/-- A `BitVec w` around a number that's too long for it (as `sorry` or `unsafe` code can make one). -/
@[noinline] def mkBV (w v : Nat) : BitVec w := ⟨⟨v, ax.elim⟩⟩

def v8 (i : Nat) : BVExpr 8 := .var i
def v4 (i : Nat) : BVExpr 4 := .var i

def exprs : List (Σ w, BVExpr w) := [
  ⟨8, .var 3⟩,
  ⟨64, .var 123456789⟩,
  ⟨8, .const 200#8⟩,
  ⟨64, .const (BitVec.ofNat 64 (2^63 + 17))⟩,
  ⟨70, .const (BitVec.ofNat 70 (2^69 + 5))⟩,
  ⟨130, .const (BitVec.ofNat 130 (2^129 + 2^70 + 3))⟩,
  ⟨8, .const (mkBV 8 300)⟩,
  ⟨130, .const (mkBV 130 (2^200 + 2^129 + 2^70 + 3))⟩,
  ⟨4, .extract 2 4 (v8 1)⟩,
  ⟨8, .bin (v8 1) .and (.const 3#8)⟩,
  ⟨8, .bin (v8 1) .or (v8 2)⟩,
  ⟨8, .bin (v8 1) .xor (v8 2)⟩,
  ⟨8, .bin (v8 1) .add (v8 2)⟩,
  ⟨8, .bin (v8 1) .mul (v8 2)⟩,
  ⟨8, .bin (v8 1) .udiv (v8 2)⟩,
  ⟨8, .bin (v8 1) .umod (v8 2)⟩,
  ⟨8, .un .not (v8 2)⟩,
  ⟨8, .un (.rotateLeft 3) (v8 2)⟩,
  ⟨8, .un (.rotateRight 5) (v8 2)⟩,
  ⟨8, .un (.arithShiftRightConst 1) (v8 2)⟩,
  ⟨8, .un .reverse (v8 2)⟩,
  ⟨8, .un .clz (v8 2)⟩,
  ⟨8, .un .cpop (v8 2)⟩,
  ⟨16, .append (v8 1) (v8 2) rfl⟩,
  ⟨24, .replicate 3 (v8 1) rfl⟩,
  ⟨8, .shiftLeft (v8 1) (v4 2)⟩,
  ⟨8, .shiftRight (v8 1) (v4 2)⟩,
  ⟨8, .arithShiftRight (v8 1) (v4 2)⟩,
  ⟨8, .bin (.un .not (.shiftLeft (v8 1) (v4 2))) .add (.extract 0 8 (.append (v8 1) (v8 2) rfl))⟩
]

def main : IO Unit := do
  for ⟨_, e⟩ in exprs do
    IO.println (hash e)
"#;

fn n(v: u64) -> Nat {
    Nat::from_u64(v)
}

fn pow2(k: usize) -> Nat {
    Nat::small(1).shiftl(&Nat::small(k))
}

fn bv(v: Nat) -> BitVec {
    BitVec::from_obj(v.into_obj())
}

fn v8(i: u64) -> BVExpr {
    c::var_override(n(8), n(i))
}

fn v4(i: u64) -> BVExpr {
    c::var_override(n(4), n(i))
}

fn bin(l: BVExpr, op: u8, r: BVExpr) -> BVExpr {
    c::bin_override(n(8), l, BVBinOp::from_repr(op), r)
}

fn un(op: Obj, e: BVExpr) -> BVExpr {
    c::un_override(n(8), BVUnOp::from_obj(op), e)
}

/// A `BVUnOp` with its `Nat` argument (`rotateLeft`, `rotateRight`, `arithShiftRightConst`).
fn un_op(tag: u8, k: usize) -> Obj {
    Obj::new_ctor(tag, [Nat::small(k).into_obj()], 0).finish()
}

/// The expressions of DRIVER, in its order.
fn exprs() -> Vec<BVExpr> {
    vec![
        v8(3),
        c::var_override(n(64), n(123456789)),
        c::const_override(n(8), bv(n(200))),
        c::const_override(n(64), bv(pow2(63).add(&n(17)))),
        c::const_override(n(70), bv(pow2(69).add(&n(5)))),
        c::const_override(n(130), bv(pow2(129).add(&pow2(70)).add(&n(3)))),
        c::const_override(n(8), bv(n(300))),
        c::const_override(
            n(130),
            bv(pow2(200).add(&pow2(129)).add(&pow2(70)).add(&n(3))),
        ),
        c::extract_override(n(8), n(2), n(4), v8(1)),
        bin(v8(1), 0, c::const_override(n(8), bv(n(3)))),
        bin(v8(1), 1, v8(2)),
        bin(v8(1), 2, v8(2)),
        bin(v8(1), 3, v8(2)),
        bin(v8(1), 4, v8(2)),
        bin(v8(1), 5, v8(2)),
        bin(v8(1), 6, v8(2)),
        un(Obj::boxed(0), v8(2)),
        un(un_op(1, 3), v8(2)),
        un(un_op(2, 5), v8(2)),
        un(un_op(3, 1), v8(2)),
        un(Obj::boxed(4), v8(2)),
        un(Obj::boxed(5), v8(2)),
        un(Obj::boxed(6), v8(2)),
        c::append_override(n(8), n(8), n(16), v8(1), v8(2)),
        c::replicate_override(n(8), n(24), n(3), v8(1)),
        c::shift_left_override(n(8), n(4), v8(1), v4(2)),
        c::shift_right_override(n(8), n(4), v8(1), v4(2)),
        c::arith_shift_right_override(n(8), n(4), v8(1), v4(2)),
        bin(
            un(
                Obj::boxed(0),
                c::shift_left_override(n(8), n(4), v8(1), v4(2)),
            ),
            3,
            c::extract_override(
                n(16),
                n(0),
                n(8),
                c::append_override(n(8), n(8), n(16), v8(1), v8(2)),
            ),
        ),
    ]
}

#[test]
fn bv_expr_hash_codes_match_stock_lean() {
    let Some(root) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-bv-expr-hash-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Driver.lean");
    std::fs::write(&file, DRIVER).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .arg("--run")
        .arg(&file)
        .output()
        .expect("lean --run");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "stock lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stock: Vec<u64> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| l.trim().parse().expect("a hash"))
        .collect();
    let ours: Vec<u64> = exprs()
        .into_iter()
        .map(|e| e.into_obj().ctor().expect("a constructor").u64(0))
        .collect();
    assert_eq!(ours.len(), stock.len(), "one hash per expression");
    eprintln!("{} expressions compared against stock Lean", stock.len());
    for (i, (a, b)) in ours.iter().zip(&stock).enumerate() {
        assert_eq!(a, b, "expression {i}: hashCode {a}, stock Lean {b}");
    }
}
