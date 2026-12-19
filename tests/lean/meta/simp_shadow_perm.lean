/-!
spec 027 FR21: the native `simp` (Step 4a) gives Meta's result with permutation theorems
(`Nat.add_comm`, `Int.mul_comm`, `and_comm`, a commutativity hypothesis): a rewrite is kept only
when its result is smaller in `acLt`'s AC-compatible order (`ACLt.main rhs e .reduceSimpleOnly`:
an LPO-like order ignoring instance arguments, `Name.lt` on constants, variables by their
declarations' order). A file elaborated in a child process with `SLEAN_DEBUG=simp-shadow`
reports no `Simp.main` call whose native result (the expression and the proof) differs from
Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_perm_dir"

def src : String := "
example (a b : Nat) : a + b = b + a := by simp [Nat.add_comm]

example (a b c : Nat) (f : Nat → Nat) : f (b + a + c) = f (c + (a + b)) := by simp [Nat.add_comm, Nat.add_left_comm]

example (x y : Int) : x * y = y * x := by simp [Int.mul_comm]

example (xs ys : List Nat) (f : Nat → Nat) : f (ys.length + xs.length) = f (xs.length + ys.length) := by simp [Nat.add_comm]

example (f : Nat → Nat → Nat) (hc : ∀ a b, f a b = f b a) (x y : Nat) : f x y = f y x := by simp [hc]

example : ∀ (a b : Nat), a + b = b + a := by intro a b; simp [Nat.add_comm]

example (p q : Prop) : (p ∧ q) = (q ∧ p) := by simp [and_comm]
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Perm.lean"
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
