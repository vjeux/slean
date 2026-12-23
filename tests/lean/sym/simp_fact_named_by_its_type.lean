import Lean
/-!
spec 023 FR112: `Sym.simp` with a fact whose type is a name for a `∀`, a definition that `simp` may unfold: an equation, `↔`, `¬` and
a plain proposition; as a theorem, as a hypothesis, and with another `∀` in front. For the last three the proof is put together under
the fact's variables, which its type binds only once it is reduced. Stock Lean proves all but the last two.
-/
abbrev AllEq (f : Nat → Nat) := ∀ n, f n = 0
abbrev AllIff (p : Nat → Prop) := ∀ n, p n ↔ True
abbrev AllNot (p : Nat → Prop) := ∀ n, ¬ p n
abbrev AllYes (p : Nat → Prop) := ∀ n, p n
abbrev Twice (p : Nat → Nat → Prop) := ∀ n, AllYes (p n)

opaque P : Nat → Prop
opaque Q : Nat → Nat → Prop
opaque f : Nat → Nat
axiom allEq : AllEq f
axiom allIff : AllIff P
axiom allNot : AllNot P
axiom allYes : AllYes P
axiom twice : Twice Q
axiom under : ∀ m, AllIff (Q m)

theorem of_eq : f 3 = 0 := by sym => simp [allEq]
theorem of_iff : P 3 := by sym => simp [allIff]
theorem of_not : P 3 = False := by sym => simp [allNot]
theorem of_yes : P 3 := by sym => simp [allYes]
theorem of_twice : Q 3 4 := by sym => simp [twice]
theorem of_under : Q 3 4 := by sym => simp [under]

example (g : Nat → Nat) (h : AllEq g) : g 3 = 0 := by sym => simp [h]
example (p : Nat → Prop) (h : AllIff p) : p 3 := by sym => simp [h]
example (p : Nat → Prop) (h : AllNot p) : p 3 = False := by sym => simp [h]
example (p : Nat → Prop) (h : AllYes p) : p 3 := by sym => simp [h]
example (q : Nat → Nat → Prop) (h : Twice q) : q 3 4 := by sym => simp [h]
example (q : Nat → Nat → Prop) (h : ∀ m, AllIff (q m)) : q 3 4 := by sym => simp [h]

/-- A definition that `simp` may not unfold: the fact speaks of itself alone. -/
def Hidden (p : Nat → Prop) := ∀ n, p n ↔ True
axiom hidden : Hidden P
example : P 3 := by sym => simp [hidden]
example (p : Nat → Prop) (h : Hidden p) : p 3 := by sym => simp [h]
