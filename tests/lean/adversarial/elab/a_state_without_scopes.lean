import Lean
/-!
spec 002 FR36: a command state whose stack of scopes is empty, which only a program makes. Lean reads the innermost scope with `head!`: it
says so and goes on with the default one, without options, a namespace or opened ones. Where a message was written there, and in the
linters, slean ended the process (Dec 24, 2026); and `set_option … in`, whose option is unknown, read a number as its options.
-/
open Lean Elab Command

/-- `x` in a state without scopes; then with the state's own again. -/
def without (x : CommandElabM Unit) : CommandElabM Unit := do
  let scopes := (← get).scopes
  modify ({ · with scopes := [] })
  let threw ← try x; pure none catch e => pure (some e)
  modify ({ · with scopes })
  if let some e := threw then IO.println s!"threw {← e.toMessageData.toString}"

run_cmd without do
  let scope ← getScope
  IO.println s!"{scope.header} {scope.currNamespace} {scope.openDecls.length} {scope.isPublic} {← getOptions}"
run_cmd without do logInfo "a line"
run_cmd without do logErrorAt (← getRef) "another"
run_cmd without do throwError "what's thrown"
run_cmd without do liftTermElabM do logInfo m!"{← Meta.inferType (mkConst ``Nat)} {← getCurrNamespace}"
/-- What each of the linters says of a command. -/
def lint (stx : Syntax) : CommandElabM Unit := do
  for linter in ← lintersRef.get do
    IO.println s!"{linter.name}"
    linter.run stx

run_cmd without do lint (← `(command| example : True := trivial))
run_cmd without do lint (← `(command| set_option none.at.all 5 in example : True := trivial))
run_cmd without do lint (← `(command| set_option linter.indexVariables true in theorem A.A.a : True := trivial))
run_cmd without do IO.println s!"{Linter.getLinterValue Linter.linter.missingDocs (← Linter.getLinterOptions)}"
run_cmd without do discard <| withScope ({ · with currNamespace := `A }) getScope
run_cmd without do modifyScope ({ · with currNamespace := `A })
run_cmd without do elabCommand (← `(command| def one := 1))
#print one
