/-!
spec 027 FR27: a `conv in` under two binders (`∃ n, ∃ m`): the conversion's goal, which the
closure makes at the local context with both, is abstracted by the engine's `mkLambdaFVars` at
each binder (`elimMVarDeps`), so the closure's metavariable is assigned through one at the outer
binder's local context, which the write-back cannot declare to Lean. The values the run assigned
are written instantiated (`instantiateMVars`, `MCtx::compress`), which name it no more (else: "a
metavariable at another local context"). In a child process with
`SLEAN_DEBUG=simp-native-stats`, the output is the reference's and no call reports a decline.
(The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_conv_two_binders_dir"

def src : String := "
theorem t (k : Nat) : (∃ n : Nat, ∃ m : Nat, k * 2 = (n + m) * 2) ↔
    ∃ n : Nat, ∃ m : Nat, k = n + m := by
  conv in _ * 2 = _ => rw [Nat.mul_left_inj (by decide)]
#print axioms t
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "ConvTwoBinders.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match declined out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
