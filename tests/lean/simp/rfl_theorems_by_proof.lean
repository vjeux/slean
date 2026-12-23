import Lean
/-!
spec 027 FR27: under `backward.dsimp.useDefEqAttr false`, `simp` asks a theorem's proof, not its `[defeq]` attribute, whether it holds by
`rfl`. slean's `simp` had no answer for the equations of a `match` then, and stopped: no recursive function had its equations ("internal
error: the native `simp` declined").
-/
set_option backward.dsimp.useDefEqAttr false
def f : Nat → Nat | 0 => 0 | n + 1 => f n + 1
example : f 2 = 2 := by simp [f]
example : f 2 = 2 := by unfold f f f; rfl
example : f 2 = 2 := by rw [f, f, f]
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
#print axioms ack.eq_def
example (x : Option Nat) : (match x with | some y => y | none => 0) = x.getD 0 := by split <;> rfl
example (x : Option Nat) (h : x = none) : (match x with | some y => y + 1 | none => 0) = 0 := by simp [h]
example (x : Option Nat) (h : x = none) : (match x with | some y => y + 1 | none => 0) = 0 := by dsimp; simp [h]
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
theorem fib5 : fib 5 = 5 := by simp [fib]
@[simp] theorem myrfl (x : Nat) : x + 0 = x := rfl
theorem viaMy (x : Nat) : x + 0 = x := myrfl x
@[simp] theorem f_zero : f 0 = 0 := by rfl
@[simp] theorem f_zero' : f 0 = 0 := by simp [f]
example : f 0 = 0 := by dsimp
example (x : Nat) : x + 0 = x := by dsimp only [viaMy]
example : f 0 + 0 = 0 := by dsimp only [f_zero']
example : f 0 + 0 = 0 := by dsimp only [f_zero, myrfl]
example : fib 5 = 5 := by grind [fib]
example : fib 5 = 5 := by cbv
example (a b : Nat) (h : a = b) : (match a, b with | 0, 0 => 1 | _, _ => 1) = 1 := by split <;> rfl
