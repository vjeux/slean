/-!
spec 027 FR27: a `simp +contextual` call whose congruence theorem's hypothesis (`ite_congr`'s
`c → x = u`, `forallTelescopeReducing` in `processCongrHypothesis`) is used as a local theorem
records its `.fvar` origin under the name Meta's `mkFreshFVarId` gives that binder (the
telescope notes it), so the native engine's answer is promoted: in a child process with
`SLEAN_DEBUG=simp-native-stats`, no call reports a decline. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_congr_hyp_origin_dir"

def src : String := "
example (c : Prop) [Decidable c] (a b : Nat) :
    (if c then (if c then a else b) else b) = (if c then a else b) := by
  simp +contextual
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CongrHypOrigin.lean"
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
