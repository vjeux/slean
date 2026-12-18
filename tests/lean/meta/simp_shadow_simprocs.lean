/-!
spec 027 FR18: the native `simp` (Step 4a) gives Meta's result through the builtin simprocs it
runs (`simprocArrayCore`: the arrays in order, the first simproc that does anything answering, its
extra arguments put back): `reduceIte` and `reduceDIte` (the condition simplified to `True` or
`False`), `dreduceIte`/`dreduceDIte` (nothing outside `dsimp`), `reduceCtorEq` when no two
different constructors face each other (`constructorApp'?`: offsets, `Nat`/`Int`/`Fin` literals,
`whnf`), and `Nat`'s literal folding (`reduceAdd`, `reduceMul`, `reduceSub`, `reduceDiv`,
`reduceMod`, `reducePow`, `reduceGcd`, `reduceSucc`, `reduceBEq`, `reduceBNe`, `reduceSubDiff` of
two literals) and its comparison and offset simprocs when they continue. A file elaborated in a
child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the
expression and the proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_simprocs_dir"

def src : String := "
example : (2 + 3 : Nat) * 4 = 20 := by simp

example (f : Nat → Nat) : f (10 - 3) = f 7 := by simp

example (f : Nat → Nat) : f (17 / 5 + 17 % 5) = f 5 := by simp

example (f : Nat → Nat) : f (2 ^ 10) = f 1024 := by simp

example (f : Nat → Nat) : f (Nat.gcd 12 18) = f 6 := by simp

example (f : Nat → Nat) : f (Nat.succ 4) = f 5 := by simp

example (f : Bool → Nat) : f ((3 : Nat) == 3) = f true := by simp

example (f : Bool → Nat) : f ((3 : Nat) != 4) = f true := by simp

example (a b : Nat) (h : a = b) : (if True then a else b) = b := by simp [h]

example (a b : Nat) : (if False then a else b) = b := by simp

example (a b : Nat) (p : Prop) [Decidable p] (hp : p) : (if p then a else b) = a := by
  simp [hp]

example (p : Prop) [Decidable p] (hp : p) (f : p → Nat) (g : ¬ p → Nat) (h : ∀ x, f x = 0) :
    (if h : p then f h else g h) = 0 := by
  simp [hp, h]

example (x y : Nat) (f : Prop → Nat) (h : f (x = y) = 0) : f (x = y) = 0 := by simp [h]

example (xs : List Nat) (f : Prop → Nat) (h : f (xs = []) = 0) : f (xs = []) = 0 := by simp [h]

example (f : Nat → Nat) (a : Nat) (h : ∀ x, f x = x) : f (a + 2 * 3) = a + 6 := by simp [h]

example (g : Nat → Nat → Nat) (a : Nat) : g (1 + 1) a = g 2 a := by simp
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Simprocs.lean"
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
