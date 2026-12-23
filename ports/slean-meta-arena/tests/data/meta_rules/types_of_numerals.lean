import Lean

/-!
From v4.37.0 on, a numeral is elaborated at its expected type itself (`mkLitTypeFor` of
src/Lean/Elab/BuiltinTerm.lean). Before, it got a synthetic metavariable for its type, unified with the expected one.
-/

open Lean Meta Elab Command Term

/-- The kind of metavariable that the type of `term` is, `expected` being its expected type. -/
def ask (what : String) (term : TermElabM Syntax) (expected : TermElabM (Option Expr)) : CommandElabM Unit :=
  liftTermElabM do
    let expected ← expected
    let e ← elabTerm (← term) expected
    let type ← instantiateMVars (← inferType e)
    let kind ← match type with
      | .mvar id => return ← show TermElabM Unit from do
        let kind := match (← id.getDecl).kind with
          | .natural => "a natural"
          | .synthetic => "a synthetic"
          | .syntheticOpaque => "an opaque"
        IO.println s!"{what}: {kind} metavariable{if expected == some type then ", the expected type" else ""}"
      | type => pure s!"{type}"
    IO.println s!"{what}: {kind}"

#eval ask "3" `(3) (return none)
#eval ask "3 at an unknown type" `(3) (some <$> mkFreshTypeMVar)
#eval ask "id 3" `(id 3) (return none)
#eval ask "id (id (id 3))" `(id (id (id 3))) (return none)
#eval ask "3 at `Fin 5`" `(3) (do return some (← elabType (← `(Fin 5))))
#eval ask "id (id (id 3)) at `Fin 5`" `(id (id (id 3))) (do return some (← elabType (← `(Fin 5))))
