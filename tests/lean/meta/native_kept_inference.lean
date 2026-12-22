import Lean

/-!
spec 027 FR41: what a native inference found in one environment does not answer in another, where
a definition's reducibility differs, nor for another configuration (as Meta's own cache, which
`modifyEnv` empties and the configuration keys), nor under other options. The output is reference
Lean's.
-/

open Lean Meta

def T := Nat → Nat
def x : T := fun n => n + 1
def U := Nat → Nat
def y : U := fun n => n + 1

/-- `c 1`'s type, when it has one, whether it is type correct, and whether it is 2. -/
def ask (c : Name) (what : String) : MetaM Unit := do
  let e := mkApp (mkConst c) (mkNatLit 1)
  let ty ← try let t ← inferType e; pure m!"{t}" catch ex => pure ex.toMessageData
  logInfo m!"{what}: {ty}, {← isTypeCorrect e}, {← isDefEqGuarded e (mkNatLit 2)}"

run_meta do
  ask ``x "T semireducible"
  setIrreducibleAttribute ``T
  ask ``x "T irreducible"
  withTransparency .all do ask ``x "T irreducible, at .all"
  ask ``x "T irreducible again"
  setReducibilityStatus ``T .semireducible
  ask ``x "T semireducible again"
  let env ← getEnv
  setIrreducibleAttribute ``U
  ask ``y "U irreducible"
  setEnv env
  ask ``y "U as it was"

def F : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → F n
axiom h : F 1

-- Each time with a new Meta cache, as another command has.
run_meta for on in [true, false, true] do
  withOptions (smartUnfolding.set · on) <| liftM (m := CoreM) <| MetaM.run' do
    logInfo m!"smartUnfolding {on}: {← inferType (mkApp (mkConst ``h) (mkNatLit 0))}"

axiom k : F 1

-- As commands, in both orders.
set_option smartUnfolding false in
#check h 0
#check h 0
#check k 0
set_option smartUnfolding false in
#check k 0
#check k 0
