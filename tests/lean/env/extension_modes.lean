import Lean
/-!
Environment extension writes under each `AsyncMode` (local, mainOnly, sync, async) from the main
branch and from theorem branches: attributes, scoped entries, declaration ranges, docstrings and
user extensions, read back from later commands.
-/
open Lean Meta Elab Command


namespace Foo
scoped notation "⟪" x "⟫" => x + 1
/-- A documented definition. -/
def double (n : Nat) := 2 * n
@[simp] theorem double_eq (n : Nat) : double n = 2 * n := rfl
end Foo

open Foo in
example : ⟪1⟫ = 2 := rfl

open Foo in
theorem uses_scoped : ⟪double 1⟫ = 3 := by simp

@[reducible] def myId (α : Type) := α
attribute [simp] Nat.add_zero
@[inline] def inl (n : Nat) := n
@[instance] def instNat : Inhabited Nat := ⟨5⟩

run_cmd do
  let env ← getEnv
  logInfo m!"doc: {repr (← findDocString? env ``Foo.double)}"
  logInfo m!"range: {(← findDeclarationRanges? ``Foo.double).isSome}"
  logInfo m!"reducible: {repr (getReducibilityStatusCore env ``myId)}"
  logInfo m!"instance: {(Meta.instanceExtension.getState env).instanceNames.contains ``instNat}"
  logInfo m!"namespace Foo: {env.contains ``Foo.double}, isNamespace {env.isNamespace `Foo}"

run_meta do
  logInfo m!"simp double_eq: {(← getSimpTheorems).isLemma (.decl ``Foo.double_eq)}"
