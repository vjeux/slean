import Lean

/-!
spec 023 FR114: operator trees (`binop%`, `unop%` and `binrel%`), as `Lean.Elab.Term.Op` elaborates them.
`toTree` elaborates every leaf, a hole too, without an expected type. Where two leaves' types have no
coercion either way (`analyze`'s `hasUncomparable`), each operator is applied as it stands. An
operator whose class has no instance at the maximal type (`hasHomogeneousInstance`) is applied to its
elaborated operands and becomes a leaf, with no node of its own.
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

axiom a : Nat
axiom b : Nat

-- Holes.
#expected_types def h1 (h : a + b = 3) : a + b = 3 := (id h : a + _ = 3)
#expected_types def h2 (h : a - b * 1 = 3) : a - b * 1 = 3 := (id h : _ - _ * 1 = 3)
#expected_types def h3 (i : Int) (h : -i = 3) : -i = 3 := (id h : -_ = 3)

-- Operands of two types without a coercion.
#expected_types example : (3#4) ++ (1#4) = 49#8 := by decide
#info_trees in
#check (3#4) ++ (1#4) = 49#8

structure Dur where
  ns : Nat

structure Ts where
  ns : Nat

instance : HSub Ts Ts Dur := ⟨fun a b => ⟨a.ns - b.ns⟩⟩

axiom t₁ : Ts
axiom t₂ : Ts
axiom t₃ : Dur

-- An operator with no instance at the operands' type.
#expected_types noncomputable def since : Dur := t₁ - (t₂)
#info_trees in
#check t₁ - (t₂) = t₃
