import Lean
/-! Every environment change at `MetaM` or above resets `MetaM`'s caches as Lean's `modifyEnv` does:
`example`s (the environment swapped in and out by `withoutModifyingEnv` and `withEnv`), data instances
and class parents made `[instance_reducible]`, well-founded definitions made `[irreducible]`
(`setReducibilityStatus`). A type class query whose answer is kept shows no search in its trace, so each
query here is asked twice, with a change between. -/

open Lean Meta

class Foo (α : Type) where foo : α → α
instance : Foo Nat := ⟨(· + 1)⟩
instance {α} [Foo α] : Foo (List α) := ⟨List.map Foo.foo⟩
def one := 1

def anAxiom (name : Name) : Declaration :=
  .axiomDecl { name, levelParams := [], type := mkSort 0, isUnsafe := false }

/-- `Foo (List Nat)` is searched, `change` runs, and it is searched again. -/
def around (what : String) (change : MetaM Unit) : MetaM Unit := do
  let query := mkApp (mkConst ``Foo) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
  let search := withOptions (·.setBool `trace.Meta.synthInstance true) do discard <| synthInstance query
  logInfo m!"{what}, before"
  search
  change
  logInfo m!"{what}, after"
  search

run_meta around "nothing" (pure ())
run_meta around "modifyEnv" (modifyEnv id)
run_meta around "setEnv" do setEnv (← getEnv)
run_meta around "withEnv" do withEnv (← getEnv) (pure ())
run_meta around "withoutModifyingEnv" (withoutModifyingEnv (pure ()))
run_meta around "a declaration taken back" (withoutModifyingEnv (addDecl (anAxiom `ax)))
run_meta around "a declaration" (addDecl (anAxiom `ax))
run_meta around "reducibility" (setReducibilityStatus ``one .instanceReducible)
run_meta around "irreducible" (setIrreducibleAttribute ``one)
run_meta around "an instance" (addInstance ``instInhabitedNat .global 100)
run_meta around "a state restored" do let s ← saveState; s.restore
run_meta around "a new depth" (withNewMCtxDepth (pure ()))
run_meta around "an attribute" (Attribute.add ``one `simp (← `(attr| simp)).raw .local)
