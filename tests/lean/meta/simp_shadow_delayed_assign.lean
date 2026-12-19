/-!
spec 027 FR27: the native `simp` (Step 4a) reads the delayed assignments its question's context
collected: a local hypothesis of an `induction` under a `have … := ?_` names a delayed-assigned
metavariable (`?f tail as`), which `simp [*]` unifies through `expandDelayedAssigned?` (before,
the engine saw a metavariable nothing assigned and left the goal unsolved, which Meta closes). A
file elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call
whose native result (the expression and the proof) differs from Meta's, and none the engine
declines. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_delayed_assign_dir"

def src : String := "
theorem t (xss : Array (Array α)) :
    (xss.foldl (fun acc xs => acc ++ xs) #[]).toList = (xss.toList.map Array.toList).flatten := by
  simp only [← Array.foldl_toList]
  generalize xss.toList = l
  have : ∀ as : Array α, (List.foldl ?_ as l).toList = as.toList ++ ?_ := ?_
  exact this #[]
  induction l with
  | nil => simp
  | cons as => induction as.toList <;> simp [*]
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "DelayedAssign.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing simp"
  | ls => IO.println s!"differing simp:\n{String.intercalate "\n" ls}"
