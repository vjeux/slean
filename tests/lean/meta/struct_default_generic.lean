import Lean
open Lean Meta

/-! instantiateStructDefaultValueFn? through its compiled generic entry (fetched with `evalConst`,
applied at MetaM with the dictionaries): a default value's function instantiated with field values
(the fields used reported), a missing field, a field value of the wrong type, structure
parameters with and without given levels, and an `id`-wrapped default. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
def envI : NonScalar := unsafe unsafeCast (inferInstance : MonadEnv MetaM)
def errI : NonScalar := unsafe unsafeCast (inferInstance : MonadError MetaM)
def liftI : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM MetaM)
def ctlI : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM MetaM)

structure S where
  x : Nat
  y : Nat := x + 1

structure P (α : Type u) where
  a : α
  b : List α := [a, a]

#eval show MetaM Unit from do
  let inst ← getFn (Unit → NonScalar → NonScalar → NonScalar → NonScalar → NonScalar → Name → Option (List Level) → Array Expr → (Name → MetaM (Option Expr)) → MetaM (Option (NameSet × Expr))) ``instantiateStructDefaultValueFn?
  let show' (r : Option (NameSet × Expr)) : MetaM String := do
    match r with
    | none => return "none"
    | some (s, e) => return s!"{s.toList} {← ppExpr (← instantiateMVars e)}"
  let fv (n : Name) : MetaM (Option Expr) := return if n == `x || n == `a then some (mkNatLit 5) else none
  IO.println (← show' (← inst () mon envI errI liftI ctlI ``S.y._default none #[] fv))
  IO.println (← show' (← inst () mon envI errI liftI ctlI ``S.y._default none #[] fun _ => return none))
  IO.println (← show' (← inst () mon envI errI liftI ctlI ``S.y._default none #[] fun _ => return some (mkConst ``Bool.true)))
  IO.println (← show' (← inst () mon envI errI liftI ctlI ``P.b._default none #[mkConst ``Nat] fv))
  IO.println (← show' (← inst () mon envI errI liftI ctlI ``P.b._default (some [Level.one]) #[mkConst ``Nat] fv))
  IO.println (← show' (← inst () mon envI errI liftI ctlI ``P.b._default none #[mkConst ``Bool] fv))
  try discard <| inst () mon envI errI liftI ctlI `NoSuchDefault none #[] fv
  catch e => IO.println s!"{← e.toMessageData.toString}"
