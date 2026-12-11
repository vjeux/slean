import Lean
open Lean Meta

/-! ppOrigin, ppSimpTheorem and SimpTheorems.erase through their compiled generic entries
(fetched with `evalConst`, applied at MetaM with the dictionaries): each origin form, a theorem's
name/priority/perm, erasing a simp lemma, its converse, a declaration to unfold, and the warning
for a name that is not a simp lemma. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
def envI : NonScalar := unsafe unsafeCast (inferInstance : MonadEnv MetaM)
def errI : NonScalar := unsafe unsafeCast (inferInstance : MonadError MetaM)
def logI : NonScalar := unsafe unsafeCast (inferInstance : MonadLog MetaM)
def ctxI : NonScalar := unsafe unsafeCast (inferInstance : AddMessageContext MetaM)
def optI : NonScalar := unsafe unsafeCast (inferInstance : MonadOptions MetaM)

theorem foo_eq : (1 : Nat) + 1 = 2 := rfl
def bar := 3

#eval show MetaM Unit from do
  let ppOrigin' ← getFn (Unit → NonScalar → NonScalar → NonScalar → Origin → MetaM MessageData) ``ppOrigin
  for o in [Origin.decl ``foo_eq, .decl ``foo_eq (post := false), .decl ``foo_eq (inv := true), .decl ``foo_eq false true, .other `hello] do
    IO.println s!"{← (← ppOrigin' () mon envI errI o).toString}"
  let ppThm ← getFn (Unit → NonScalar → NonScalar → NonScalar → SimpTheorem → MetaM MessageData) ``ppSimpTheorem
  let thms ← mkSimpTheoremFromConst ``foo_eq (prio := 1234)
  IO.println s!"{← (← ppThm () mon envI errI thms[0]!).toString}"
  IO.println s!"{← (← ppThm () mon envI errI { thms[0]! with perm := true }).toString}"
  let erase' ← getFn (Unit → NonScalar → NonScalar → NonScalar → NonScalar → SimpTheorems → Origin → MetaM SimpTheorems) ``SimpTheorems.erase
  let d : SimpTheorems := {}
  let d ← d.addConst ``foo_eq
  let d ← d.addDeclToUnfold ``bar
  IO.println s!"{d.isLemma (.decl ``foo_eq)} {d.isDeclToUnfold ``bar}"
  let d1 ← erase' () mon logI ctxI optI d (.decl ``foo_eq)
  IO.println s!"{d1.isLemma (.decl ``foo_eq)} {d1.erased.contains (.decl ``foo_eq)}"
  let d2 ← erase' () mon logI ctxI optI d (.decl ``foo_eq (inv := true))
  IO.println s!"{d2.isLemma (.decl ``foo_eq)}"
  let d3 ← erase' () mon logI ctxI optI d (.decl ``bar)
  IO.println s!"{d3.isDeclToUnfold ``bar}"
  let d4 ← erase' () mon logI ctxI optI d (.decl ``Nat.add)
  IO.println s!"{d4.isLemma (.decl ``foo_eq)}"
