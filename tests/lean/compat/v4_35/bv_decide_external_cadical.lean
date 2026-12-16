import Std.Tactic.BVDecide

/-!
spec 036 FR5 (Layer 2): `bv_decide` on Lean v4.35 — external `cadical`, 9-arg
`lratBitblaster`, 3-field `Reflect.State`, `EvalStepConfig` `BitVec.ofNat`, and
`instDecidableEqBitVec` (no v4.36 `BitVec.instLinearOrderPackage`).
-/

example (x y : BitVec 16) : (x &&& y) = (y &&& x) := by
  bv_decide

example (x : BitVec 16) (n : Nat) (h : x = 0) : x >>> n = 0 := by
  bv_decide
