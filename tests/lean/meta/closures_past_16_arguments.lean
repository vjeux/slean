-- min-lean: 4.36.0 (up to v4.35.0 stock Lean's interpreter ends the process where it applies a closure to more than 16 arguments at once)
import Lean
open Lean Meta Elab Term

/-! A closure of one of Lean's own functions, from `evalConst`, applied to more than 16 arguments at once, the monad's
state and context among them: the call that `generic_meta3` and its neighbours make in two steps. -/

def getFn (α : Type) (name : Name) : TermElabM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def ctl : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM TermElabM)
def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad TermElabM)
def lift : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM TermElabM)

#eval show TermElabM Unit from do
  let mapLetDecl' ← getFn (Unit → NonScalar → NonScalar → NonScalar → Name → Expr → Expr →
    (Expr → TermElabM Expr) → Bool → LocalDeclKind → Bool → TermElabM Expr) ``mapLetDecl
  let mapLetTelescope' ← getFn (Unit → NonScalar → NonScalar → NonScalar → Expr →
    (Array Expr → Expr → TermElabM Expr) → Bool → Bool → Bool → Bool → TermElabM Expr) ``mapLetTelescope
  let letBounded' ← getFn (Unit → NonScalar → NonScalar → Unit → Expr → Option Nat →
    (Array Expr → Expr → TermElabM String) → Bool → Bool → Bool → TermElabM String) ``letBoundedTelescope
  let nat := Lean.mkConst ``Nat
  let lets ← elabTerm (← `(let a := 1; have b := 2; fun (c : Nat) => a + b + c)) none
  let e ← mapLetDecl' () ctl mon lift `v nat (mkNatLit 5) (fun x => mkAppM ``Nat.succ #[x]) false .default true
  IO.println s!"mapLetDecl: {← ppExpr e}"
  let e ← mapLetTelescope' () ctl mon lift lets (fun _ b => pure b) false true false true
  IO.println s!"mapLetTelescope: {← ppExpr e}"
  for n in [0, 1, 2] do
    IO.println (← letBounded' () ctl mon () lets (some n) (fun xs b => return s!"{xs.size} ⊢ {← ppExpr b}") false true false)
