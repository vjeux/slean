import Lean
/-!
spec 027 FR18: `omega` asks instance synthesis for the `Decidable` instances of its proofs, as Lean's `mkDecideProof` does, so a user's
instance of higher priority is in the proof, and one that can't be computed with makes `omega` fail. slean's wrote core's instances.
-/
open Lean Meta

/-- The instances the proof of `n` uses, its auxiliary theorems included. -/
def instances (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (m, _) in env.constants.map₂.toList do
    if n.isPrefixOf m then
      let some (.thmInfo i) := env.find? m | continue
      for c in i.value.getUsedConstants do
        if (← isInstance c) && !out.contains c then out := out.push c
  return out.qsort Name.lt

/-! Core's instances. -/
theorem a1 (x : Nat) (h : ¬ x = 0) : x / 2 < x := by omega
theorem a2 (x : Nat) : x * 2 < x * 2 + 1 := by omega
theorem a3 (x y : Int) (h : 3 * x + 5 * y = 1) (h' : 0 ≤ x) (h'' : x ≤ 1) : False := by omega
theorem a4 (x : Nat) : x % 2 ^ 3 < 8 := by omega
theorem a5 (x : Int) : x % 2 ^ 3 < 8 := by omega
#eval instances `a1
#eval instances `a2
#eval instances `a3
#eval instances `a4
#eval instances `a5

/-! One that can't be computed with: a local instance, then a global one of high priority. -/
theorem c1 [∀ p : Prop, Decidable p] (x : Nat) : x / 2 ≤ x := by omega
theorem c2 (dec : ∀ p : Prop, Decidable p) (x : Int) : x * 2 < x * 2 + 1 := by omega
section
attribute [local instance high] Classical.propDecidable
theorem c3 (x : Nat) : x % 2 < 2 := by omega
end
section
open Classical in
theorem c4 (x : Nat) : x % 2 < 2 := by omega
theorem c5 (x : Nat) : x % 2 < 2 := by classical omega
#eval instances `c4
#eval instances `c5
end

/-! No instance. -/
section
attribute [-instance] instDecidableEqBool
theorem d1 (x : Nat) : x / 2 ≤ x := by omega
end
section
attribute [-instance] instDecidableOr
theorem d2 (x : Nat) : x * 2 < x * 2 + 1 := by omega
end
section
attribute [-instance] instDecidableNot
theorem d3 (x : Nat) : x / 2 ≤ x := by omega
end
section
attribute [-instance] Int.decLt
theorem d4 (x : Nat) : x / 2 ≤ x := by omega
end

/-! A user's, of higher priority. -/
instance (priority := high) myOr {p q : Prop} [dp : Decidable p] [dq : Decidable q] : Decidable (p ∨ q) :=
  match dp with
  | isTrue h => isTrue (Or.inl h)
  | isFalse h => match dq with
    | isTrue h' => isTrue (Or.inr h')
    | isFalse h' => isFalse (fun x => x.elim h h')
instance (priority := high) myNot {p : Prop} [dp : Decidable p] : Decidable (¬ p) :=
  match dp with
  | isTrue h => isFalse (fun f => f h)
  | isFalse h => isTrue h
instance (priority := high) myBool (a b : Bool) : Decidable (a = b) := instDecidableEqBool a b
instance (priority := high) myInt (a b : Int) : Decidable (a = b) := Int.instDecidableEq a b
instance (priority := high) myNatLe (a b : Nat) : Decidable (a ≤ b) := Nat.decLe a b
instance (priority := high) myNatLt (a b : Nat) : Decidable (a < b) := Nat.decLt a b
instance (priority := high) myIntLt (a b : Int) : Decidable (a < b) := Int.decLt a b
theorem b1 (x : Nat) (h : ¬ x = 0) : x / 2 < x := by omega
theorem b2 (x : Nat) : x * 2 < x * 2 + 1 := by omega
theorem b3 (x y : Int) (h : 3 * x + 5 * y = 1) (h' : 0 ≤ x) (h'' : x ≤ 1) : False := by omega
theorem b4 (x : Nat) : x % 2 ^ 3 < 8 := by omega
theorem b5 (x : Int) : x % 2 ^ 3 < 8 := by omega
#eval instances `b1
#eval instances `b2
#eval instances `b3
#eval instances `b4
#eval instances `b5
