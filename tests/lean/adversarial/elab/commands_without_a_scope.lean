import Lean
/-!
spec 002 FR36: commands and messages in a state whose stack of scopes is empty, which only a program makes: Lean reports the empty list and goes on with the
default scope.
-/
open Lean Meta Elab Command
/-- What `x` says in a state without any scope: its reports go into a file of their own, since how often it asks for the scope isn't what this is about. -/
def scopeless (what : String) (x : CommandElabM Unit) : CommandElabM Unit := do
  let s ← get
  let act : CommandElabM String := do try x; return "done" catch e => return s!"error: {← e.toMessageData.toString}"
  let b ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let old ← IO.setStderr (.ofBuffer b)
  let r ← liftIO <| EIO.toIO' ((act.run { fileName := "f", fileMap := default, snap? := none, cancelTk? := none }).run { s with scopes := [] })
  discard <| IO.setStderr old
  let (r, s') ← match r with
    | .ok r => pure r
    | .error e => throw e
  IO.println s!"{what}: {r}, {s'.scopes.length} scopes"
  for m in s'.messages.toList.drop s.messages.toList.length do IO.println s!"  {← m.data.toString}"
run_cmd
  scopeless "logInfo" (logInfo "said")
  scopeless "logWarning" (logWarning "said")
  scopeless "logError" (logError "said")
  scopeless "logInfoAt" (logInfoAt .missing m!"{mkConst ``Nat}")
  scopeless "throwError" (throwError "thrown")
  scopeless "getScope" (do IO.println s!"{(← getScope).header} {(← getScope).currNamespace} {← getCurrNamespace} {(← getOpenDecls).length} {(← getOptions)}")
  scopeless "def" (do elabCommand (← `(def a := 1)))
  scopeless "example" (do elabCommand (← `(example : 1 = 1 := rfl)))
  scopeless "#eval" (do elabCommand (← `(#eval 1)))
  scopeless "#check" (do elabCommand (← `(#check Nat)))
  scopeless "section" (do elabCommand (← `(section)))
  scopeless "end" (do elabCommand (← `(end)))
  scopeless "namespace" (do elabCommand (← `(namespace A)))
  scopeless "open" (do elabCommand (← `(open Nat)))
  scopeless "variable" (do elabCommand (← `(variable (n : Nat))))
  scopeless "set_option" (do elabCommand (← `(set_option pp.all true)))
  scopeless "universe" (do elabCommand (← `(universe u)))
  scopeless "def, with linters" (do elabCommandTopLevel (← `(def b := 1)))
  scopeless "theorem, with linters" (do elabCommandTopLevel (← `(theorem A.A.b : 1 = 1 := rfl)))
  scopeless "example, with linters" (do elabCommandTopLevel (← `(example (l : List Nat) (i : Nat) (h : i < l.length) := l[i])))
  scopeless "runLinters" (runLinters (← `(def c := 1)))
  scopeless "runTermElabM" (runTermElabM fun xs => logInfo m!"{xs.size}")
  scopeless "liftTermElabM" (liftTermElabM (logInfo "in a term"))
  scopeless "liftCoreM" (liftCoreM (logInfo "in core"))
