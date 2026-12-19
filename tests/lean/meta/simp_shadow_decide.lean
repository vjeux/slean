/-!
spec 027 FR27: the native `simp` (Step 4a) runs `simp +decide` (`simpUsingDecide` after the pre
and post steps: a closed proposition whose `Decidable` instance's `decide` reduces at default
transparency becomes `True` or `False`; a non-proposition or one without an instance goes on) and
`+instances` (`dsimp` visits instance arguments too, also under `backward.dsimp.instances`). A
file elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call
whose native result (the expression and the proof) differs from Meta's, and none the engine
declines. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_decide_dir"

def src : String := "
example : (3 : Nat) ∣ 12 := by simp +decide

example : ¬ (2 : Nat) ∣ 7 := by simp +decide

example (x : Nat) (h : x = 1) : x + (if 3 < 5 then 0 else 1) = 1 := by simp +decide [h]

example (p : Prop) (hp : p) : p ∧ [1, 2, 3].length = 3 := by simp +decide [hp]

example (f : Nat → Nat) (a b : Nat) (h : f (a + b) = 0) : f (@HAdd.hAdd Nat Nat Nat instHAdd a b) = 0 := by
  simp +instances [h]

set_option backward.dsimp.instances true in
example (f : Nat → Nat) (a : Nat) (h : f a = 0) : f (id a) = 0 := by simp [h]
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Decide.lean"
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
