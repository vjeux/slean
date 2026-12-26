/-!
spec 027 FR43, FR20: a type mismatch's message is worked out each time it is printed, in a run of `MetaM` of its own whose
caches are empty. Its note counts what isn't unfolded because a module doesn't expose it, so the numbers MUST be the same
whatever this thread reduced before: by itself, after a question in the same run, after one in another run.
`mkUnfoldAxiomsNote` called in the run that did the reducing finds Meta's caches as they are, and counts less.

slean counted with what the thread's last question had left. `morew`'s `MorewTest/NLP.lean` has such a message in a
`#guard_msgs`, and some builds of it failed: a line of the note was missing.

A child `lean` compiles the module `NoteOnItsOwnA` and then elaborates a module that imports it, and its output is printed.
-/

def moduleA : String := "module

public structure R where
  x : Nat

@[no_expose] private def lt : R → R → Prop
  | ⟨a⟩, ⟨b⟩ => a < b
@[no_expose] private def le : R → R → Prop
  | ⟨a⟩, ⟨b⟩ => a ≤ b

@[no_expose] public instance instLTR : LT R := ⟨lt⟩
@[no_expose] public instance instLER : LE R := ⟨le⟩
"

def moduleB : String := "module

import NoteOnItsOwnA
import Lean
open Lean Meta

/-- The message as text, now and on this thread. -/
meta def text (m : MessageData) : MetaM String := do (← addMessageContext m).toString

/-- `x` in a run of its own, as a message is printed. -/
meta def alone (x : MetaM α) : MetaM α := do
  let (lctx, mctx) := (← getLCtx, ← getMCtx)
  let ctx := { fileName := \"<alone>\", fileMap := default, options := ← getOptions }
  return (← (x.run' { lctx } { mctx }).toIO ctx { env := ← getEnv }).1

run_meta
  withLocalDeclD `a (.const ``R []) fun a => withLocalDeclD `b (.const ``R []) fun b => do
    let r := Expr.const ``R []
    let (ilt, ile) := (Expr.const ``instLTR [], Expr.const ``instLER [])
    let lt (x y : Expr) := mkAppN (.const ``LT.lt [0]) #[r, ilt, x, y]
    let le (x y : Expr) := mkAppN (.const ``LE.le [0]) #[r, ile, x, y]
    let before : List (String × MetaM Unit) := [
      (\"nothing\", pure ()),
      (\"the instance of `<` reduced\", discard <| whnf ilt),
      (\"the instance of `≤` reduced\", discard <| whnf ile),
      (\"two `<` compared\", discard <| isDefEq (lt a b) (lt b a)),
      (\"two `≤` compared\", discard <| isDefEq (le a b) (le b a)),
      (\"`≤` and `<` compared\", discard <| isDefEq (le a b) (lt a b))]
    for (x, y) in [(le a b, lt a b), (lt a b, lt b a), (le a b, le b a)] do
      let m ← mkHasTypeButIsExpectedMsg x y
      for (what, k) in before do
        k
        logInfo m!\"after {what} in this run: {← text m}\"
        alone k
        logInfo m!\"after {what} in another run: {← text m}\"
      for (what, k) in before do
        logInfo m!\"the note in one run with {what}: {← alone do k; text (← mkUnfoldAxiomsNote x y)}\"
"

/-- What a child `lean` prints for `args`, this directory on the search path. -/
def child (args : Array String) : IO String := do
  let cwd ← IO.currentDir
  let path := match ← IO.getEnv "LEAN_PATH" with
    | some p => s!"{cwd}:{p}"
    | none => cwd.toString
  let o ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args
    env := #[("LEAN_PATH", some path)]
  }
  return s!"{o.stdout}{o.stderr}exit code {o.exitCode}"

#eval show IO Unit from do
  IO.FS.writeFile "NoteOnItsOwnA.lean" moduleA
  IO.FS.writeFile "NoteOnItsOwnB.lean" moduleB
  let a ← child #["-o", "NoteOnItsOwnA.olean", "NoteOnItsOwnA.lean"]
  IO.println a
  IO.println (← child #["NoteOnItsOwnB.lean"])
