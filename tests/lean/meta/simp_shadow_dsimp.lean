/-!
spec 027 FR21: the native `simp` (Step 4a) gives Meta's result where its `dsimp` changes a
dependent argument or a binder's domain: an `rfl` theorem's rewrite (`drewritePre`/`drewritePost`),
a dsimproc that rewrites (`Nat.reduceAdd` in a type), and `dsimpReduce`'s beta and projection
reductions, under `fun` and `∀` too (`transformWithCache`: `mkLambdaFVars`/`mkForallFVars` over the
visited domains). A file elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no
`Simp.main` call whose native result (the expression and the proof) differs from Meta's. (The
reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_dsimp_dir"

def src : String := "
example (f : (n : Nat) → Fin (n + 1) → Nat) (x : Fin ((fun k => k + 1) 2)) : f ((fun k => k) 2) x = f 2 x := by simp

example (p : Nat × Nat) (g : (n : Nat) → Fin (n + 1) → Nat) (x : Fin ((p.1, p.2).1 + 1)) : g (p.1, p.2).1 x = g p.1 x := by simp

example (xs : List Nat) (_h : ∀ x : Fin ((xs ++ []).length), x.val < xs.length) : True := by simp

example (f : Nat → Nat) : (fun (x : (fun _ => Nat) 0) => f x) = f := by simp

example (P : (n : Nat) → Fin (n + 1) → Prop) (x : Fin (2 + 1)) (h : P 2 x) : P (1 + 1) x := by simp; exact h

example (s : List Nat) (P : (l : List Nat) → l.length = s.length → Prop) (hp : P s rfl) :
    P (s ++ []) (by simp) := by simp; exact hp
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Dsimp.lean"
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
