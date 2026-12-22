import Lean
open Lean

/-! spec 014 FR31: the exceptions Lean's kernel throws on the terms it checks (`appTypeMismatch`,
`funExpected`, `typeExpected`, `invalidProj`, `letTypeMismatch`) carry Lean's terms and local
context: `addDecl` prints them, and a program that matches on the exception sees its kind. -/

def check (n : Name) (type value : Expr) : CoreM Unit := do
  let decl := Declaration.defnDecl
    { name := n, levelParams := [], type, value, hints := .opaque, safety := .safe }
  match (← getEnv).addDeclCore 0 512 decl none with
  | .ok _ => IO.println s!"{n}: accepted"
  | .error e =>
    let kind := match e with
      | .appTypeMismatch .. => "appTypeMismatch"
      | .funExpected .. => "funExpected"
      | .typeExpected .. => "typeExpected"
      | .invalidProj .. => "invalidProj"
      | .letTypeMismatch .. => "letTypeMismatch"
      | .declTypeMismatch .. => "declTypeMismatch"
      | .other .. => "other"
      | _ => "another"
    IO.println s!"{n}: {kind}"
    logError (e.toMessageData (← getOptions))

def tNat : Expr := mkConst ``Nat
def tBool : Expr := mkConst ``Bool
def arrow (a b : Expr) : Expr := .forallE `a a b .default
def idAt (t a : Expr) : Expr := mkApp2 (mkConst ``id [1]) t a
def lit (n : Nat) : Expr := .lit (.natVal n)

-- An argument of another type than the function's domain.
#eval check `bad1 tNat (idAt tNat (mkConst ``Bool.true))
-- Under a binder, whose variable the message names.
#eval check `bad2 (arrow tNat tNat) (.lam `x tNat (idAt tBool (.bvar 0)) .default)
-- Under a `let`.
#eval check `bad3 tNat (.letE `y tNat (lit 1) (idAt tBool (.bvar 0)) false)
-- A dependent function's type, its binder instantiated.
#eval check `bad4 tNat (mkApp2 (mkConst ``Eq.refl [1]) tNat (mkConst ``Bool.true))
-- An application of a term that is not a function.
#eval check `bad5 tNat (mkApp (lit 1) (lit 2))
-- A binder whose type is not a type.
#eval check `bad6 (arrow tNat tNat) (.lam `x (lit 1) (.bvar 0) .default)
-- A projection past the structure's fields.
#eval check `bad7 tNat (.proj ``Prod 2 (mkApp4 (mkConst ``Prod.mk [0, 0]) tNat tNat (lit 1) (lit 2)))
-- A `let` value of another type than the `let`'s.
#eval check `bad8 tNat (.letE `y tBool (lit 1) (lit 0) false)
-- Two binders of one name: the outer variable is shadowed where the message names it.
#eval check `bad9 (arrow tNat (arrow tBool tNat))
  (.lam `x tNat (.lam `x tBool (idAt tBool (.bvar 1)) .default) .default)
-- The argument's type, inferred under the binder.
#eval check `bad10 (arrow tNat tNat)
  (.lam `x tNat (idAt tBool (mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 0))) .default)
-- A `let` type that is not a type.
#eval check `bad11 tNat (.letE `y (lit 1) (lit 1) (lit 0) false)
-- An unsafe definition's value, checked with the definition added: its exception's environment
-- holds it.
#eval show CoreM Unit from do
  let decl := Declaration.defnDecl
    { name := `bad12, levelParams := [], type := arrow tNat tNat, hints := .opaque, safety := .unsafe,
      value := .lam `x tNat (mkApp (mkConst `bad12) (mkConst ``Bool.true)) .default }
  match (← getEnv).addDeclCore 0 512 decl none with
  | .ok _ => IO.println "bad12: accepted"
  | .error e => logError (e.toMessageData (← getOptions))
