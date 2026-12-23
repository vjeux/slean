/-!
spec 027 FR27: a `simp` call with a `let` variable among its arguments runs under
`withTrackingZetaDeltaSet` (`trackZetaDelta`, the variable in `zetaDeltaSet`). The native engine
answers it, and the variables its reductions unfolded go to Meta's `zetaDeltaFVarIds`, which
`SimpM.run` adds to the used theorems: `simp?` suggests what the reference does. In a child
process with `SLEAN_DEBUG=simp-native-stats`, every call is answered natively (none declined or
left to Meta). (The reference prints no stats.)
-/

example : let x := 2; x + 1 = 3 := by intro x; simp? [x]
example (y : Nat) : let x := y; x = y := by intro x; simp? [x]
example : let x := 2; decide (x = 2) = true := by intro x; simp? [x]
example (f : Nat → Nat) (h : ∀ n, f n = 0) : let x := 2; f x = 0 := by intro x; simp? [x, h]

def dir : System.FilePath := "simp_promote_track_zeta_delta_dir"

def src : String := "
example : let x := 2; x + 1 = 3 := by intro x; simp? [x]
example (y : Nat) : let x := y; x = y := by intro x; simp? [x]
example : let x := 2; decide (x = 2) = true := by intro x; simp? [x]
example (f : Nat → Nat) (h : ∀ n, f n = 0) : let x := 2; f x = 0 := by intro x; simp? [x, h]
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "TrackZetaDelta.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match notNative out.stderr with
  | [] => IO.println "every simp call native"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
