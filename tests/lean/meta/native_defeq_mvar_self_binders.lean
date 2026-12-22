/-!
spec 027 FR20: the native `isDefEq` opens each binder `isDefEqBinding` opens under the name
Meta's `mkFreshFVarId` gives it, so that a term handed to Lean names that variable as Meta's
does. `?g s t =?= ?g s (t + 1)` under the two functions' binders (`isDefEqMVarSelf`) assigns `?g`
a constant function of an auxiliary metavariable whose type, `Fin (?k s t + 1)`, mentions the
binders, as Meta's does; the answer declares that metavariable in Meta's context, and the file
elaborates as the reference's does. In a child process with `SLEAN_DEBUG=defeq-native-stats`, no
question declines (the reference prints no stats). Positive control: with the binders' names not
noted, the answer's metavariable cannot be written back and the question declines (`a type the
encoding cannot express`), an internal error.
-/

def dir : System.FilePath := "native_defeq_mvar_self_binders_dir"

def src : String := "
set_option linter.unusedVariables false

theorem foo : True :=
  let g := fun s t : Nat => (_ : Fin (_ + 1))
  have h1 : (fun s t => g s t) = (fun s t => g s (t + 1)) := rfl
  have h2 : g 0 0 = (0 : Fin 1) := rfl
  trivial

set_option pp.letVarTypes true in
#print foo
"

/-- The native `isDefEq`'s and `whnf`'s stats on standard error, when a question declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "-native: answered").length > 1 && (l.splitOn "falling back: []").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "MVarSelfBinders.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "defeq-native-stats"),
      ("SLEAN_INTERNAL_NO_SESSION_SERVER", some "1")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match declined out.stderr with
  | [] => IO.println "no declined isDefEq"
  | ls => IO.println s!"declined isDefEq:\n{String.intercalate "\n" ls}"
