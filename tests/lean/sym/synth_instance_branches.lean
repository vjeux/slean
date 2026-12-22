import Lean

/-!
spec 027 FR26: what `Sym.synthInstance?` (grind's) keeps from query to query holds in the
environment it was found in and those that went on from it, not in another that went on from the
same one, as after a rollback: with another instance, or another definition made reducible. The
output is reference Lean's.
-/

open Lean Meta

class C (α : Type) where c : Nat
@[reducible] def i1 : C Nat := ⟨1⟩
@[reducible] def i2 : C Nat := ⟨2⟩

def ask (what : String) (α : Name) : MetaM Unit := do
  let ty := mkApp (mkConst ``C) (mkConst α)
  logInfo m!"{what}: {← Sym.SymM.run (Sym.synthInstance? ty)}, {← synthInstance? ty}"

run_meta do
  let env ← getEnv
  ask "no instance" ``Nat
  for i in [``i1, ``i2] do
    addInstance i .global 1000
    ask s!"{i}" ``Nat
    setEnv env
  ask "no instance" ``Nat

attribute [instance] i1
def A := Nat
def B := Nat

run_meta do
  let env ← getEnv
  for (a, b) in [(``A, ``B), (``B, ``A)] do
    setReducibilityStatus a .reducible
    ask s!"{a} reducible, {a}" a
    ask s!"{a} reducible, {b}" b
    setEnv env
