import Lean
open Lean Meta

/-! getDefaultInstances(Priorities), Instances.erase, Meta.forEachSorryM and
Declaration.forEachSorryM through their compiled generic entries (fetched with `evalConst`,
applied at MetaM with the dictionaries): the default instances of a class with one (and of one
without), the priorities, erasing an instance and a non-instance, and the sorries found in a term
(each once, nothing below them) and in a declaration's type and value. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
def envI : NonScalar := unsafe unsafeCast (inferInstance : MonadEnv MetaM)
def errI : NonScalar := unsafe unsafeCast (inferInstance : MonadError MetaM)
def liftI : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM MetaM)
def ctlI : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM MetaM)

#eval show MetaM Unit from do
  let prios ← getFn (Unit → NonScalar → NonScalar → MetaM PrioritySet) ``getDefaultInstancesPriorities
  let defs ← getFn (Unit → NonScalar → NonScalar → Name → MetaM (List (Name × Nat))) ``getDefaultInstances
  IO.println s!"{(← prios () mon envI).toList}"
  IO.println s!"{← defs () mon envI ``OfNat}"
  IO.println s!"{← defs () mon envI ``Inhabited}"
  let erase ← getFn (Unit → NonScalar → NonScalar → Instances → Name → MetaM Instances) ``Instances.erase
  let insts := instanceExtension.getState (← getEnv)
  let insts' ← erase () mon errI insts ``instInhabitedNat
  IO.println s!"{insts.instanceNames.contains ``instInhabitedNat} {insts'.instanceNames.contains ``instInhabitedNat} {insts'.erased.contains ``instInhabitedNat}"
  try discard <| erase () mon errI insts ``Nat.add catch e => IO.println s!"{← e.toMessageData.toString}"
  let forEachSorry ← getFn (Unit → NonScalar → NonScalar → NonScalar → Expr → (Expr → MetaM Unit) → MetaM Unit) ``Meta.forEachSorryM
  let s1 ← mkSorry (mkConst ``Nat) false
  let s2 ← mkLabeledSorry (mkConst ``Nat) true false
  let e := mkApp2 (mkConst ``Nat.add) s1 (mkApp2 (mkConst ``Nat.add) s1 (mkApp (mkConst ``Nat.succ) s2))
  let found ← IO.mkRef (#[] : Array Expr)
  forEachSorry () mon liftI ctlI e fun s => found.modify (·.push s)
  IO.println s!"{(← found.get).size} {(← found.get).map (·.isSorry)}"
  let declForEach ← getFn (Unit → NonScalar → NonScalar → NonScalar → Declaration → (Expr → MetaM Unit) → MetaM Unit) ``Declaration.forEachSorryM
  let decl := Declaration.defnDecl { name := `foo, levelParams := [], type := mkConst ``Nat, value := e, hints := .opaque, safety := .safe }
  found.set #[]
  declForEach () mon liftI ctlI decl fun s => found.modify (·.push s)
  IO.println s!"{(← found.get).size}"
