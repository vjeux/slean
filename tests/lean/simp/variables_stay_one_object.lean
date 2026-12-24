import Std.Tactic.BVDecide
import Lean
/-!
spec 027 FR47: a variable that `simp`, `dsimp`, `simp_all` or `rw` leaves in a term is the object that it was there, whatever else
was met before. `bv_decide` goes by a term's address: with a second object for `n` it had two variables for it, and found a
"counterexample" in which `n` was 8 and 192.
-/
open Lean Meta Elab Tactic

/-- The variables of `e`, each with how many objects it is there. -/
unsafe def objectsImpl (e : Expr) : Array (FVarId × Nat) := Id.run do
  let mut out : Array (FVarId × Nat) := #[]
  let mut todo := [e]
  let mut done : Std.HashSet USize := {}
  repeat
    let x :: rest := todo | break
    todo := rest
    if done.contains (ptrAddrUnsafe x) then continue
    done := done.insert (ptrAddrUnsafe x)
    match x with
    | .fvar id =>
      match out.findIdx? (·.1 == id) with
      | some i => out := out.modify i fun (x, n) => (x, n + 1)
      | none => out := out.push (id, 1)
    | .app f a => todo := f :: a :: todo
    | .lam _ d b _ | .forallE _ d b _ => todo := d :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | _ => pure ()
  return out
@[implemented_by objectsImpl] opaque objects (e : Expr) : Array (FVarId × Nat)

/-- Says which variables of the goal are there as more than one object. -/
elab "objects" what:str : tactic => withMainContext do
  let more := (objects (← instantiateMVars (← getMainTarget))).filter (·.2 > 1)
  let said ← more.mapM fun (x, n) => return s!"{← x.getUserName}: {n}"
  logInfo m!"{what.getString}: {if said.isEmpty then "one each" else ", ".intercalate said.toList}"
  admitGoal (← getMainGoal)

set_option linter.all false
set_option warn.sorry false
section
variable (p : Nat → Nat → Prop) (f : Nat → Nat) (n m : Nat)
example : ∀ k, p (n + 0) n ∧ p k n := by simp; objects "simp"
example : ∀ k, p (n + 0) n ∧ p k n := by simp only [Nat.add_zero]; objects "simp only"
example : ∀ k, p (n + 0) n ∧ p k n := by dsimp; objects "dsimp"
example : ∃ k, p (n + 0) n ∧ p k n := by simp; objects "simp, ∃"
example : p (n + 0) m → ∀ k, p k n ∨ p m (0 + n) := by simp; objects "simp, →"
example : p (n + 0) m → ∀ k, p k n ∨ p m (0 + n) := by simp +contextual; objects "simp +contextual"
example (h : m = n) : (∀ k, p m n ∧ p k n) ∧ p m m := by simp only [h]; objects "simp only [h]"
example (h : m = n) : (∀ k, p m n ∧ p k n) ∧ p m m := by simp only [← h]; objects "simp only [← h]"
example (h : ∀ i, p i n → i = m) : ∀ k, p (m + 0) n ∧ p k n := by simp_all; objects "simp_all"
example : let j := n; ∀ k, p j n ∧ p k (j + 0) := by simp; objects "simp, let"
example : ∀ k, p (n + 0) n ∧ p k n := by simp [show ∀ i, i + 0 = i from fun _ => rfl]; objects "simp [term]"
example (h : ∀ i, f i = i) : p (f n) n → ∀ k, p k n := by rw [h]; objects "rw"
example (h : f m = n) : p (f m) n → ∀ k, p k n := by rw [h]; objects "rw, a hypothesis' side"

/-! The same after another tactic has met the variable, as another object. -/
example : ∀ k, p (n + 0) n ∧ p k n := by have h : n < n + 1 := by omega
                                         simp; objects "omega, simp"
example : ∀ k, p (n + 0) n ∧ p k n := by have h : n < n + 1 := by simp
                                         simp; objects "simp, simp"
example : ∀ k, p (n + 0) n ∧ p k n := by have h : f (n + 0) = n := sorry
                                         simp at h ⊢; objects "simp at h ⊢"
example : ∀ k, p (n + 0) n ∧ p k n := by have h : f (n + 0) = n := sorry
                                         simp at *; objects "simp at *"
example : ∀ k, p (n + 0) n ∧ p k n := by have h : f (n + 0) = n := sorry
                                         dsimp at h ⊢; objects "dsimp at h ⊢"
example : p (n + 0) n → ∀ k, p k n := by have h : f (n + 0) = n := sorry
                                         simp_all; objects "simp_all, another"
example (h : ∀ i, f i = i) : p (f n) n → ∀ k, p k n := by have h2 : n < n + 1 := by omega
                                                          rw [h]; objects "omega, rw"
example (h : ∀ i, f i = i) : p (f n) n → ∀ k, p k n := by have h2 : n < n + 1 := by simp
                                                          simp only [h]; objects "simp, simp only"
example : p (n + 0) n → ∀ k, p k n := by conv in n + 0 => rw [Nat.add_zero]
                                         objects "conv in, rw"
example : p (n + 0) n → ∀ k, p k n := by conv in n + 0 => simp
                                         objects "conv in, simp"
example : ∀ k, p (n + 0) n ∧ p k n := by by_cases h : n = 3
                                         · subst h; simp; objects "by_cases, subst"
                                         · simp [h]; objects "by_cases"
-- (two objects, where the goal has two)
example : ∀ k, p k n := by have h : n < 5 := sorry
                           revert h; objects "revert"
example : ∀ k, p (k + 0) n := by have h : n < 5 := sorry
                                 revert h; simp; objects "revert, simp"
end

/-! `bv_decide` after them. -/
section
variable (n m : BitVec 8) (f : BitVec 8 → BitVec 8)
example : 0 < n → n ≤ 10 → ∀ k, k < n → k ≤ 10 := by simp; bv_decide
example : 0 < n → n ≤ 10 → ∀ k, k < n → k ≤ 10 := by simp; intro a b c d; bv_decide
example : 0 < n → n ≤ 10 → ∀ k, k < n → k ≤ 10 := by dsimp; bv_decide
example : 0 < n → n ≤ 10 → ∀ k, k < n → k ≤ 10 := by simp only [BitVec.ofNat_eq_ofNat]; bv_decide
example (a : 0 < n) (b : n ≤ 10) : ∀ k, k < n → k ≤ 10 := by simp at a b ⊢; bv_decide
example (h : m = n) : m ≤ 10 → ∀ k, k < n → k ≤ 10 := by simp only [h]; bv_decide
example (h : f m = n) : f m ≤ 10 → ∀ k, k < n → k ≤ 10 := by rw [h]; bv_decide
example (x : Bool) : (x && true) = true → n ≤ 10 → ∀ k, k < n → k ≤ 10 ∧ x = true := by simp; bv_decide
example (n : UInt8) : 0 < n → n ≤ 10 → ∀ k, k < n + 0 → k ≤ 10 := by simp; bv_decide
example : 0 < n → n ≤ 10 → ∀ k, k < n → k ≤ 10 := by have h : n < n + 1 ∨ True := by simp
                                                     simp; bv_decide
example : 0 < n → n ≤ 10 → ∀ k, k < n → k ≤ 10 := by have h : n + 0 = n ∧ n < 200 := sorry
                                                     simp at h ⊢; bv_decide
example : 0 < n → n ≤ 10 → ∀ k, k < n + 0 → k ≤ 10 := by have h : n + 0 < 200 := sorry
                                                         simp_all; bv_decide
example (h : f m = n) : ∀ k, k < f m → f m ≤ 10 → k ≤ 10 := by have h2 : n < n + 1 ∨ True := by simp
                                                               simp only [h]; bv_decide
-- (and what's false stays so)
example : 0 < n → n ≤ 11 → ∀ k, k < n → k ≤ 9 := by simp; bv_decide
example : n ≤ 10 → ∀ k, k < m → k ≤ 10 := by simp; bv_decide
end
