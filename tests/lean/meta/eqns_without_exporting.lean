import Lean
open Lean Meta

/-! Outside a `module` file, `withoutExporting` runs its body with no `modifyEnv`, so the
`Meta.State.cache` survives `getUnfoldEqnFor?` and `getEqnsFor?` on an already-generated
theorem: inferring the same type again creates no fresh free variables, against Lean. -/

def foo (n : Nat) : Nat := n + 1

#eval show MetaM Unit from do
  let e := mkLambda `x .default (mkConst ``Nat) (mkApp (mkConst ``foo) (.bvar 0))
  let _ ← getUnfoldEqnFor? ``foo (nonRec := true)
  let _ ← getEqnsFor? ``foo
  let _ ← inferType e
  let n1 := (← getNGen).idx
  let _ ← inferType e
  let n2 := (← getNGen).idx
  let r ← getUnfoldEqnFor? ``foo (nonRec := true)
  let _ ← inferType e
  let n3 := (← getNGen).idx
  let r2 ← getEqnsFor? ``foo
  let _ ← inferType e
  let n4 := (← getNGen).idx
  IO.println s!"{r} {r2} {n2 - n1} {n3 - n2} {n4 - n3}"
