module

public import Lean

/-!
spec 027 FR20, spec 023 FR34: a native `isDefEq` or resolution that meets a constant the
environment does not have throws Lean's `Unknown constant` (`getUnfoldableConst?`), not `false`
or `none`: in an exported scope, unfolding a private definition of the module (`MyCopy`) to
compare `Base2 Nat` with `Base2 (MyCopy Nat)`, or to look `Base2 (MyCopy Nat)` up in the instance
index, throws with Lean's message and its note on the private declaration, also after a question
out of the exported scope loaded the definition; out of it, the comparison answers `true`.
-/

open Lean Meta

class Base2 (α : Type) where
  b : α

instance : Base2 Nat := ⟨0⟩

def MyCopy (α : Type) := α

def copyConst : MetaM Expr := pure (mkConst ``MyCopy)

public def test : MetaM Unit := do
  let a := mkConst ``Nat
  let l := mkApp (mkConst ``Base2) a
  let r := mkApp (mkConst ``Base2) (mkApp (← copyConst) a)
  for exp in [false, true] do
    let s ← withExporting (isExporting := exp) do
      try
        let b ← isDefEq l r
        pure s!"{b}"
      catch e => pure s!"threw: {← e.toMessageData.toString}"
    IO.println s!"isDefEq, exporting={exp}: {s}"
    let s ← withExporting (isExporting := exp) do
      try
        let i ← synthInstance? r
        pure s!"{i.isSome}"
      catch e => pure s!"threw: {← e.toMessageData.toString}"
    IO.println s!"synthInstance?, exporting={exp}: {s}"

#eval test
