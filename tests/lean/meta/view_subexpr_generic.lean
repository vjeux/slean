import Lean
open Lean Meta SubExpr

/-! viewSubexpr through its compiled generic entry (fetched with `evalConst`, applied at MetaM
with the dictionaries): the subexpression at a position, its free variables under lambdas,
foralls and lets (instantiated), the type coordinate (inferType), mdata skipped, and the
invalid-coordinate error. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
def liftI : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM MetaM)
def ctlI : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM MetaM)
def errI : NonScalar := unsafe unsafeCast (inferInstance : MonadError MetaM)

#eval show MetaM Unit from do
  let view ← getFn (Unit → NonScalar → NonScalar → NonScalar → NonScalar → Unit → (Array Expr → Expr → MetaM String) → Pos → Expr → MetaM String) ``viewSubexpr
  let nat := mkConst ``Nat
  let body := mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkNatLit 2)
  let lam := mkLambda `x .default nat body
  let e := mkApp lam (mkNatLit 5)
  let letE := mkLet `y nat (mkNatLit 3) (mkApp2 (mkConst ``Nat.mul) (mkBVar 0) (mkBVar 0))
  let visit (fvars : Array Expr) (s : Expr) : MetaM String := do
    return s!"{← fvars.mapM fun x => do pure (toString (← ppExpr x))} ⊢ {← ppExpr s}"
  let cases : List (String × Pos × Expr) := [
    ("root", Pos.root, e),
    ("fn", Pos.root.pushAppFn, e),
    ("arg", Pos.root.pushAppArg, e),
    ("lam domain", Pos.root.pushAppFn.pushBindingDomain, e),
    ("lam body", Pos.root.pushAppFn.pushBindingBody, e),
    ("lam body arg", Pos.root.pushAppFn.pushBindingBody.pushAppArg, e),
    ("type of lam body", Pos.root.pushAppFn.pushBindingBody.pushType, e),
    ("let type", Pos.root.pushLetVarType, letE),
    ("let value", Pos.root.pushLetValue, letE),
    ("let body", Pos.root.pushLetBody, letE),
    ("mdata", Pos.root.pushAppArg, mkMData {} e),
    ("type", Pos.root.pushType, e),
    ("type then fn", Pos.root.pushType.pushAppFn, mkApp (mkConst ``List.nil [Level.zero]) nat)]
  for (n, p, t) in cases do
    try IO.println s!"{n}: {← view () mon liftI ctlI errI () visit p t}"
    catch ex => IO.println s!"{n}: error {← ex.toMessageData.toString}"
  try IO.println s!"{← view () mon liftI ctlI errI () visit Pos.root.pushAppFn nat}"
  catch ex => IO.println s!"invalid: error {← ex.toMessageData.toString}"
  try IO.println s!"app coordinate 0 of an application: {← view () mon liftI ctlI errI () visit (Pos.root.pushAppArg.pushProj) e}"
  catch ex => IO.println s!"app coordinate 0: error {← ex.toMessageData.toString}"
