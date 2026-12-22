/-!
spec 027 FR27: a `conv in` under a binder: `conv`'s pattern runs `Simp.main` with a `pre` that
runs the conversion on the occurrence under `∃ n`, whose goal, a metavariable the closure makes,
has a type with metadata (`_lhsGoal`). The question's decoder, lent to the run with its tables
lent to the context, decodes that type while the run goes on: it numbers the map after the ones
it numbered before, and the write-back finds it (over its emptied tables it took slot 0, which
the context's table did not hold: "a type the encoding cannot express"). In a child process with
`SLEAN_DEBUG=simp-native-stats`, the output is the reference's and no call reports a decline.
(The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_conv_goal_metadata_dir"

def src : String := "
theorem t (k : Nat) : (∃ n : Nat, k * 2 = n * 2) ↔ ∃ n : Nat, k = n := by
  conv in _ * 2 = _ => rw [Nat.mul_left_inj (by decide)]
#print axioms t
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "ConvGoalMetadata.lean"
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
