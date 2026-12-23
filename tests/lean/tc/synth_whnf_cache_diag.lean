import Lean
/-!
spec 023 FR105: a type class search leaves in Meta's caches what its reductions found.

`twice Nat` is a subgoal of three queries. Each search unfolds it, and what `whnf` made of it stays in
Meta's `whnf` cache: the second and the third search count two unfoldings less than the first.
-/
open Lean Meta

class C (α : Type) where
  val : Nat
instance : C Nat := ⟨1⟩
@[reducible] def once (α : Type) := C α
@[reducible] def twice (α : Type) := once α
instance [twice Nat] : C (List Nat) := ⟨2⟩
instance [twice Nat] : C (Array Nat) := ⟨3⟩
instance [twice Nat] : C (Option Nat) := ⟨4⟩

/-- The unfoldings the query about `n Nat` counts. -/
def ask (n : Name) : MetaM Unit := do
  let count (c : Name) : MetaM Nat := return (← get).diag.unfoldCounter.find? c |>.getD 0
  let (a, b) := (← count ``twice, ← count ``once)
  discard <| synthInstance? (mkApp (mkConst ``C) (mkApp (mkConst n [0]) (mkConst ``Nat)))
  logInfo m!"{n}: twice {(← count ``twice) - a}, once {(← count ``once) - b}"

run_meta withOptions (diagnostics.set · true) do
  ask ``List
  ask ``Array
  ask ``Option
  ask ``List
