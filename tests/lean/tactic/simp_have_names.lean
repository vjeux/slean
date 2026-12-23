/-! `simp` on a chain of `have`s that it changes only up to the names of bound variables: it leaves the chain as it is
(Lean's `==` on terms doesn't see such names), so the names are the ones the chain was written with. -/
axiom P : (Nat → Nat) → (Nat → Nat) → Nat → Prop
axiom f : Nat → Nat → Nat
axiom g : (Nat → Nat) → (Nat → Nat) → Nat
set_option linter.unusedVariables false

macro "keeping " t:term : tactic =>
  `(tactic| simp (config := { zeta := false, zetaHave := false }) only [$t:term])

-- the body
example : (have a := f 1 1; P (fun x => f x a) (fun y => f y a) 1) ∧ 0 + 1 = 3 := by keeping Nat.zero_add
example : (let a := f 1 1; P (fun x => f x a) (fun y => f y a) 1) ∧ 0 + 1 = 3 := by keeping Nat.zero_add
example : (have a := f 1 1; have b := f a 2; P (fun x => f x a) (fun y => f y a) b) ∧ 0 + 1 = 3 := by
  keeping Nat.zero_add
-- the body, where a value changes
example : (have a := 0 + 2; P (fun x => f x a) (fun y => f y a) a) ∧ 0 + 1 = 3 := by keeping Nat.zero_add
-- the body, where the `have` is not used
example : (have a := f 1 1; P (fun x => f x 1) (fun y => f y 1) 1) ∧ 0 + 1 = 3 := by keeping Nat.zero_add
-- a value
example : (have a := g (fun x => f x 1) (fun y => f y 1); P (f a) (f a) a) ∧ 0 + 1 = 3 := by keeping Nat.zero_add
example : (have a := g (fun x => f x 1) (fun y => f y 1); have b := 0 + a; P (f a) (f a) b) ∧ 0 + 1 = 3 := by
  keeping Nat.zero_add
-- a value that the type of the body names
example : (have n := g (fun x => f x 1) (fun y => f y 1); Fin.last n).val = 3 ∧ 0 + 1 = 3 := by keeping Nat.zero_add
example : (have n := g (fun x => f x 1) (fun y => f y 1); have k := 0 + n; Fin.last n).val = 3 ∧ 0 + 1 = 3 := by
  keeping Nat.zero_add

-- the proof: no step for the chain
theorem kept (h : ∀ a, P (fun x => f x a) (fun y => f y a) 1) :
    (have a := f 1 1; P (fun x => f x a) (fun y => f y a) 1) ∧ 0 + 1 = 1 := by
  keeping Nat.zero_add
  exact ⟨h _, trivial⟩
set_option pp.proofs true
#print kept
