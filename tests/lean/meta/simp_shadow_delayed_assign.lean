/-!
spec 027 FR27: the native `simp` (Step 4a) reads the delayed assignments its question's context
collected: a local hypothesis of an `induction` under a `have … := ?_` names a delayed-assigned
metavariable (`?f tail as`), which `simp [*]` unifies through `expandDelayedAssigned?` (before,
the engine saw a metavariable nothing assigned and left the goal unsolved, which Meta closes). A
file elaborated in a child process with `SLEAN_DEBUG=simp-native-stats` answers every call natively, none declined, and none the engine
declines. (The reference prints no stats.)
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

/-- The native simp's stats on standard error (none from the reference): the calls it
declined. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "DelayedAssign.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
