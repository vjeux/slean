import Lean

/-!
spec 027 FR28: the native elaborator's `TermInfo`s carry the `expectedType?` Lean's elaborators
give them, which the language server's `$/lean/plainTermGoal` shows. An arrow elaborates each side
with `elabType` (against its own `Sort ?u`) and leaves the expected type alone; a type ascription's
type, and a structure instance's `{ .. : T }`, is `elabType`'d; an operator tree's own node
(`Op.toExprCore`'s `mkTermInfo .anonymous`) has none.
-/
open Lean Elab Command

/-- Elaborates `c` and logs the `expectedType?` of every `TermInfo` its info trees hold. -/
elab "#expected_types " c:command : command => do
  let before := (← getInfoState).trees.size
  elabCommand c
  let trees := (← getInfoState).trees
  for i in [before:trees.size] do
    trees[i]!.visitM' (postNode := fun ci info _ => do
      if let .ofTermInfo ti := info then
        let ety ← ci.runMetaM ti.lctx do
          match ti.expectedType? with
          | some t => return m!"{← Meta.ppExpr t}"
          | none => return m!"none"
        logInfo m!"{ti.stx} : {ety}")

set_option pp.mvars false

#expected_types axiom R : (Nat → Prop) → Prop
#expected_types axiom R₂ : Bool → (Nat → Bool)
#expected_types theorem eq_self' : ∀ x : Nat, x = x := fun _ => rfl
#expected_types def succ' (n : Nat) : Nat := n + 1
#expected_types def neg' (n : Int) : Int := -n + (n : Int)
#expected_types example : (1 : Nat) + 2 = 3 := rfl
#expected_types def lt' (n : Nat) : Bool := n < 3 && n ≠ 4
#expected_types def pair (n : Nat) : Nat × Nat := (n, n * 2)
#expected_types def asc (n : Nat) : Nat := ((n : Nat) : Nat)
#expected_types def pt : Nat × Nat := { fst := 1, snd := 2 : Nat × Nat }
#expected_types def app' (α : Type) (x : α) : α := (fun (y : α) => y) x
