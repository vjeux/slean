/-!
spec 027 FR27: the native `simp` (Step 4a) answers where it declined before: an automatically
generated congruence theorem (`mkCongrSimpCore?`, for a function with no `congr_simp` constant)
whose proof casts an argument through several equations (`mkCast`, one `substCore` per equation),
and `autoUnfold` (`unfold?`: a definition with smart unfolding unfolded, a definition whose value
is a matcher's application unfolded and reduced by Lean's `reduceMatcher?`). A file elaborated in
a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result
differs from Meta's, and none the engine declines. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_cast_unfold_dir"

def src : String := "
example (f : (a b : Nat) → a < b → Nat) (h : 1 + 1 < 3) : f (1 + 1) 3 h = f 2 3 (by decide) := by
  simp

def double : Nat → Nat
  | 0 => 0
  | n+1 => double n + 2

example : double 2 = 4 := by simp (config := { autoUnfold := true })

def pred' : Nat → Nat
  | 0 => 0
  | n+1 => n

example : pred' 5 = 4 := by simp (config := { autoUnfold := true })
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CastUnfold.lean"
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
