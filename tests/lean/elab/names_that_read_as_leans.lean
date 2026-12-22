import Lean
import Std.Tactic.BVDecide
/-!
Constants of one component whose names read as Lean's of several: `«Nat.add»` is another constant than
`Nat.add` (spec 002 FR38). Each means something else here, and whatever computes with Lean's constants
must leave these alone: the compiler's constant folding, `simp` and its simprocs, `omega`, `grind`,
`cbv`, `bv_decide` and `decide`.
-/

@[noinline] def «Nat.add» (a b : Nat) : Nat := a * b + 1000
@[noinline] def «Nat.succ» (a : Nat) : Nat := a + 500
@[noinline] def «Nat.mul» (a b : Nat) : Nat := a + b + 1000
@[noinline] def «Nat.shiftRight» (a b : Nat) : Nat := a + b
@[noinline] def «Nat.log2» (a : Nat) : Nat := a
@[noinline] def «Nat.beq» (a b : Nat) : Bool := !(a == b)
@[noinline] def «Nat.decEq» (a b : Nat) : Bool := a != b
@[noinline] def «Int.negSucc» (a : Nat) : Int := a
@[noinline] def «UInt8.add» (a b : UInt8) : UInt8 := a * b
@[noinline] def «UInt64.ofNat» (a : Nat) : UInt64 := UInt64.ofNat (a + 7)
@[noinline] def «Char.ofNat» (a : Nat) : Char := Char.ofNat (a + 1)
@[noinline] def «Array.size» (_ : Array Nat) : Nat := 2 ^ 70
@[noinline] def «HAdd.hAdd» (_ _ _ : Type) (_ : Nat) (a b : Nat) : Nat := a * b
def «BitVec.ofBool» (b : Bool) : BitVec 1 := BitVec.ofBool !b

#eval («Nat.add» 3 4, «Nat.succ» 3, «Nat.mul» 3 4, «Nat.shiftRight» 12 2, «Nat.log2» 8, «Nat.beq» 3 3)
#eval («Nat.decEq» 3 3, «Int.negSucc» 3, «UInt8.add» 3 4, «UInt64.ofNat» 3, «Char.ofNat» 65, «Array.size» #[1, 2])

example : «HAdd.hAdd» Nat Nat Nat 0 3 4 = 12 := by cbv
example : «Nat.succ» 3 = 503 := by cbv
example : «Nat.add» 3 4 = 1012 := by simp [«Nat.add»]
example : «Nat.add» 3 4 = 1012 := by grind [«Nat.add»]
example : «Nat.add» 3 4 = 1012 := by decide
example (x : Nat) (h : «Nat.add» 3 4 = x) : x = «Nat.add» 3 4 := by omega
-- What holds of Lean's constants alone:
example : «Nat.add» 3 4 = 7 := by simp
example : «Nat.succ» 3 = 4 := by cbv
example : «Int.negSucc» 3 = -4 := by simp
example : «Nat.beq» 3 3 = true := by decide
example (c : Bool) : «BitVec.ofBool» c = BitVec.ofBool c := by bv_decide

/-! Simprocs that read as Lean's: `simp` runs the user's. -/

open Lean Meta Simp

opaque f : Nat → Nat
axiom f_eq : ∀ n, f n = 7

simproc_decl «Nat.reduceAdd» (f _) := fun e => do
  let .app _ n := e | return .continue
  return .done { expr := mkNatLit 7, proof? := some (mkApp (mkConst ``f_eq) n) }

simproc_decl «Nat.reduceSucc» (f _) := fun _ => return .continue

example : f 3 = 7 := by simp only [«Nat.reduceAdd»]
example : f 3 = 7 := by simp [«Nat.reduceAdd»]
example : f 3 + (1 + 2) = 10 := by simp only [«Nat.reduceAdd»]
example : f (1 + 2) + (1 + 2) = 10 := by simp only [«Nat.reduceAdd», Nat.reduceAdd]
example : f 3 = 7 := by simp only [«Nat.reduceSucc»]
example : Nat.succ 3 = 4 := by simp only [«Nat.reduceSucc»]
