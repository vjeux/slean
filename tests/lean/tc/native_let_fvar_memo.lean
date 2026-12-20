import Lean
open Lean Meta

class Foo (α : Type) where

instance : Foo Nat := ⟨⟩

/-- Runs `x` with a name generator that makes the same ids each time. -/
def withRestartedNGen (x : MetaM α) : MetaM α := do
  let ngen ← getNGen
  try
    setNGen { namePrefix := `_fv_let }
    x
  finally
    setNGen ngen

run_meta do
  let a ← withRestartedNGen <| withLocalDeclD `α (mkSort 1) fun α => do
    return (← synthInstance? (mkApp (mkConst ``Foo) α)).isSome
  -- The same `FVarId`, now a `let` variable with value `Nat`, under another local instance (so
  -- that Meta's resolution cache, keyed by the local instances, does not answer).
  let b ← withRestartedNGen <| withLetDecl `α (mkSort 1) (mkConst ``Nat) fun α =>
    withLocalDeclD `i (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)) fun _ => do
      return (← synthInstance? (mkApp (mkConst ``Foo) α)).isSome
  logInfo m!"{a} {b}"
