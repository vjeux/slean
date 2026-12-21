/-! grind's preprocessor runs its definitional passes on each fact after `simp`
(`preprocessImpl`: `Sym.unfoldReducible`, `abstractNestedProofs`, `markNestedSubsingletons`,
`eraseIrrelevantMData`, `foldProjs`, `Sym.normalizeLevels`), and on the terms `preprocessLight`
and `markProof` take. slean runs them natively: in the native question of the `simp` call, or,
under a trace option, in one of their own. The facts below reach each pass: reducible
definitions `simp` leaves (a binder's type), nested proofs whose terms are not atoms (auxiliary
theorems), `Decidable` instances, class-typed binders, binders over proofs, and universe levels to
normalize. Each `grind` call fails, its diagnostics printing the facts as the passes left them;
the traced calls print each fact before and after preprocessing. -/

-- spec 027 FR45: grind's preprocessing passes run natively, their facts as Lean's.

set_option linter.unusedVariables false

abbrev Pos (x : Nat) : Prop := 0 < x

abbrev twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

abbrev MyNat := Nat

example (f : Nat → Nat) (h : ∀ x, Pos x → twice f x = x) (a : Nat) : f (f a) = a := by
  grind

example (f : MyNat → Nat) (h : ∀ x : MyNat, ∀ y : MyNat, f x = f y) (a : MyNat) :
    f a = 1 := by
  grind

example (xs : Array Nat) (i j : Nat) (h1 : i < j) (h2 : j ≤ xs.size)
    (h : ∀ k (hk : k < xs.size), xs[k] = 0) :
    xs[i]'(Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_refl _))) = 1 := by
  grind

example (p : Nat → Prop) [DecidablePred p] (a b : Nat)
    (h : ∀ x, (if p x then a else b) = a) : (if p 3 then a else b) = b := by
  grind

example (q : Prop) [Decidable q] (h : ∀ [inst : Decidable q], (if q then 1 else 2) = 1) :
    (if q then 1 else 2) = 2 := by
  grind

example (P : Nat → Prop) (f : (x : Nat) → P x → Nat)
    (h : ∀ x (hx : P x), f x hx = x) (a : Nat) (ha : P a) : f a ha = a + 1 := by
  grind

universe u v

set_option pp.universes true in
example {α : Type u} {β : Type v} (f : ULift.{max u v} α → β) (g : β → ULift.{max u v} α)
    (h : ∀ x, g (f x) = x) (y z : ULift.{max u v} α) : g (f y) = z := by
  grind

set_option trace.grind.simp true in
example (f : MyNat → Nat) (h : ∀ x : MyNat, ∀ y : MyNat, f x = f y) (a : MyNat) :
    f a = 1 := by
  grind

set_option trace.grind.simp true in
example (xs : Array Nat) (i j : Nat) (h1 : i < j) (h2 : j ≤ xs.size)
    (h : ∀ k (hk : k < xs.size), xs[k] = 0) :
    xs[i]'(Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_refl _))) = 1 := by
  grind

set_option trace.grind.simp true in
example (p : Nat → Prop) [DecidablePred p] (a b : Nat)
    (h : ∀ x, (if p x then a else b) = a) : (if p 3 then a else b) = b := by
  grind
