import Lean
open Lean Meta Elab Term

/-! Meta.Basic's monad-generic telescopes through their compiled generic entries (fetched with
`evalConst`, applied at TermElabM with the dictionaries): forallTelescope(Reducing),
forallBoundedTelescope, lambda(Bounded)Telescope, lambdaLetTelescope, let(Bounded)Telescope, and
the rebuilding mapLetDecl, mapLetDeclZeta, mapLetTelescope and mapLambdaLetTelescope. -/

/-- Apart from the application around it: up to v4.35.0 stock Lean's interpreter ends the process where it applies a
closure to more than 16 arguments at once. -/
@[noinline] def apart (x : α) : α := x

def getFn (α : Type) (name : Name) : TermElabM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def ctl : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM TermElabM)
def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad TermElabM)
def lift : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM TermElabM)

abbrev T := TermElabM String
abbrev K := Array Expr → Expr → T
abbrev G (β : Type) := Unit → NonScalar → NonScalar → Unit → β
abbrev GL (β : Type) := Unit → NonScalar → NonScalar → NonScalar → β

def MyPi := ∀ (n : Nat), n = n

def show' (xs : Array Expr) (b : Expr) : T := do
  let names ← xs.mapM fun x => return toString (← x.fvarId!.getUserName).eraseMacroScopes
  return s!"{names.toList} ⊢ {← ppExpr b}"

#eval show TermElabM Unit from do
  let forallTelescope' ← getFn (G (Expr → K → Bool → T)) ``forallTelescope
  let forallTelescopeReducing' ← getFn (G (Expr → K → Bool → Bool → T)) ``forallTelescopeReducing
  let forallBounded' ← getFn (G (Expr → Option Nat → K → Bool → Bool → T)) ``forallBoundedTelescope
  let lambdaTelescope' ← getFn (G (Expr → K → Bool → T)) ``lambdaTelescope
  let lambdaBounded' ← getFn (G (Expr → Nat → K → Bool → T)) ``lambdaBoundedTelescope
  let lambdaLet' ← getFn (G (Expr → K → Bool → Bool → T)) ``lambdaLetTelescope
  let letTelescope' ← getFn (G (Expr → K → Bool → Bool → Bool → T)) ``letTelescope
  let letBounded' ← getFn (G (Expr → Option Nat → K → Bool → Bool → Bool → T)) ``letBoundedTelescope
  let pi ← elabTerm (← `(∀ (a : Nat) (b : Bool), Nat → a = a)) none
  let lam ← elabTerm (← `(fun (x y : Nat) => let z := x + y; z)) none
  let lets ← elabTerm (← `(let a := 1; have b := 2; fun (c : Nat) => a + b + c)) none
  IO.println (← forallTelescope' () ctl mon () pi show' false)
  IO.println (← forallTelescope' () ctl mon () (mkConst ``MyPi) show' false)
  IO.println (← forallTelescopeReducing' () ctl mon () (mkConst ``MyPi) show' false false)
  IO.println (← forallBounded' () ctl mon () pi (some 2) show' false false)
  IO.println (← forallBounded' () ctl mon () (mkConst ``MyPi) (some 0) show' false true)
  IO.println (← forallBounded' () ctl mon () (mkConst ``MyPi) none show' false false)
  IO.println (← lambdaTelescope' () ctl mon () lam show' false)
  IO.println (← lambdaBounded' () ctl mon () lam 1 show' false)
  IO.println (← lambdaLet' () ctl mon () lam show' false true)
  IO.println (← letTelescope' () ctl mon () lets show' false true false)
  IO.println (← letTelescope' () ctl mon () lets show' false true true)
  IO.println (← letTelescope' () ctl mon () lets show' false false false)
  IO.println (← apart (letBounded' () ctl mon () lets (some 1) show' false true false))
  let mapLetDecl' ← getFn (GL (Name → Expr → Expr → (Expr → TermElabM Expr) → Bool → LocalDeclKind → Bool → TermElabM Expr)) ``mapLetDecl
  let mapLetDeclZeta' ← getFn (GL (Name → Expr → Expr → (Expr → TermElabM Expr) → Bool → LocalDeclKind → TermElabM Expr)) ``mapLetDeclZeta
  let mapLetTelescope' ← getFn (GL (Expr → (Array Expr → Expr → TermElabM Expr) → Bool → Bool → Bool → Bool → TermElabM Expr)) ``mapLetTelescope
  let mapLambdaLet' ← getFn (GL (Expr → (Array Expr → Expr → TermElabM Expr) → Bool → Bool → Bool → TermElabM Expr)) ``mapLambdaLetTelescope
  let nat := Lean.mkConst ``Nat
  let e1 ← apart (mapLetDecl' () ctl mon lift `v nat (mkNatLit 5) (fun x => mkAppM ``Nat.succ #[x]) false .default true)
  IO.println s!"mapLetDecl: {← ppExpr e1}"
  let e2 ← apart (mapLetDecl' () ctl mon lift `v nat (mkNatLit 5) (fun _ => pure (mkNatLit 0)) true .default true)
  IO.println s!"mapLetDecl unused: {← ppExpr e2}"
  let e2' ← apart (mapLetDecl' () ctl mon lift `v nat (mkNatLit 5) (fun _ => pure (mkNatLit 0)) true .default false)
  IO.println s!"mapLetDecl unused kept: {← ppExpr e2'}"
  let e3 ← apart (mapLetDeclZeta' () ctl mon lift `w nat (mkNatLit 7) (fun x => mkAppM ``Nat.succ #[x]) false .default)
  IO.println s!"mapLetDeclZeta: {← ppExpr e3}"
  let e4 ← apart (mapLetTelescope' () ctl mon lift lets (fun _ b => pure b) false true false true)
  IO.println s!"mapLetTelescope: {← ppExpr e4}"
  let e5 ← mapLambdaLet' () ctl mon lift lam (fun _ b => mkAppM ``Nat.succ #[b]) false true true
  IO.println s!"mapLambdaLetTelescope: {← ppExpr e5}"
