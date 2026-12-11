/-! The unused-`Decidable` linter (onUnusedInstancesWhere, collectUnnecessaryInstanceBinderIdxsWhere,
collectFVarsOutsideOfProofs and the run body) against Lean: an instance the statement never uses,
two of them, one used only inside a proof in the statement, used ones, the `Decidable`
namespace exemption, instances behind other binders and a `let`, an instance of a `Prop` class,
and a statement with `sorry`. -/

set_option linter.extra.unusedDecidableInType true

theorem t1 (α : Type) [DecidableEq α] (a : α) : a = a := rfl

theorem t2 (p q : Prop) [Decidable p] [Decidable q] : p → p := id

theorem t3 (p : Prop) [Decidable p] (_h : (if p then 1 else 1) = 1) : True := trivial

theorem t4 (p : Prop) [Decidable p] (n : Nat) (_h : n = (if p then 0 else 0)) :
    ∀ m : Nat, (h' : m = n) → let k := m; k = n := by intro m h' k; exact h'

theorem Decidable.t5 (p : Prop) [Decidable p] : True := trivial

theorem t6 (p : Prop) [DecidablePred (fun _ : Nat => p)] (x : Nat) (hx : x = x) : x = x := hx

instance t7 (α : Type) [DecidableEq α] [Inhabited α] : Nonempty α := ⟨default⟩

theorem t8 (r : Nat → Nat → Prop) [DecidableRel r] (a b : Nat)
    (_h : decide (r a b) = decide (r a b)) : True := trivial

theorem t9 (p : Prop) [Decidable p]
    (_h : (⟨0, (show 0 < 1 from if p then Nat.zero_lt_one else Nat.zero_lt_one)⟩ : Fin 1) =
      ⟨0, Nat.zero_lt_one⟩) : True := trivial

theorem t10 (p : Prop) [Decidable p] : (sorry : Prop) := sorry
