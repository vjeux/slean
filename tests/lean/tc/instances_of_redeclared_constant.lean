import Lean
/-! spec 023 FR97: a constant declared, asked about in type class queries, taken back and declared
again as something else: each query is answered with the constant of its own environment. -/
open Lean Meta

class C (α : Type) where c : Nat
class E (α : Type) where e : Nat
class F (α : Type) where f : Nat
@[reducible] instance iC : C Nat := ⟨1⟩
@[reducible] instance iE {α : Type} [C α] : E α := ⟨2⟩
@[reducible] instance iF {α : Type} [E α] : F α := ⟨3⟩

/-- Whether `c D` has an instance, and what `D` reduces to, asked twice. -/
def ask (c : Name) : MetaM String := do
  let ty := mkApp (mkConst c) (mkConst `D)
  let r := (← synthInstance? ty).isSome
  return s!"{r} {(← synthInstance? ty).isSome} {← withReducible (whnf (mkConst `D))}"

/-- `D` as `Nat` and as `Bool` by turns, each time taken back as `save` says. -/
def byTurns (c : Name) (save : MetaM (MetaM Unit)) : MetaM Unit := do
  let mut bad := #[]
  for i in [0:100] do
    let back ← save
    addDecl <| .defnDecl {
      name := `D, levelParams := [], type := mkSort 1
      value := mkConst (if i % 2 == 0 then ``Nat else ``Bool)
      hints := .abbrev, safety := .safe }
    setReducibilityStatus `D .reducible
    let r ← ask c
    unless r == (if i % 2 == 0 then "true true Nat" else "false false Bool") do
      bad := bad.push s!"{i}: {r}"
    back
  logInfo m!"{c}: {bad.size} of 100 wrong {bad.toList.take 3}"

def environment : MetaM (MetaM Unit) := do
  let env ← getEnv
  return setEnv env
def state : MetaM (MetaM Unit) := do
  let s ← saveState
  return s.restore

run_meta byTurns ``C environment
run_meta byTurns ``E environment
run_meta byTurns ``F environment
run_meta byTurns ``C state
run_meta byTurns ``E state
run_meta byTurns ``F state
