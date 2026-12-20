/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result where its reductions expand `let`s
and `have`s (`reduceStep` under `zeta`: `expandLet`), under binders too, and where the default
discharger proves a hypothesis under `∀`s by `rfl` (`dischargeRfl`: `forallTelescope`, a
metavariable at an equation's head assigned by `isDefEq`, `mkLambdaFVars`). A file elaborated in
a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result
(the expression and the proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_let_dir"

def src : String := "
example (f : Nat → Nat) : (let x := 2; f x + x) = f 2 + 2 := by simp

example (xs : List Nat) : (let n := xs.length; n + 0) = xs.length := by simp

example (p : Nat → Prop) (h : ∀ n, p n) : ∀ n, p (let m := n; m) := by simp [h]

example (f : Nat → Nat → Nat) (h : ∀ x y, f x y = x) : ∀ a, f a (have b := a; b) = a := by simp [h]

example (g : Nat → Nat) (h : ∀ x, g x = 0) (P : Prop) (hp : P) : (∀ x : Nat, g x = 0 → P) := by simp [h, hp]

theorem map_congr' {f g : Nat → Nat} (h : ∀ x, f x = g x) (xs : List Nat) : xs.map f = xs.map g := by
  simp [funext h]

example (xs : List Nat) (f : Nat → Nat) : (xs.map f).length = xs.length := by simp [map_congr']
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Let.lean"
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
