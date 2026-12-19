/-!
spec 027 FR21: the native `simp` (Step 4a) gives Meta's result under `simp +contextual`: each
hypothesis of an implication between propositions (`simpArrow`: `implies_congr_ctx`,
`implies_dep_congr_ctx`) and each proof a binder introduces (`withNewLemmas`) becomes a simp
theorem (`preprocess`: an equation, an `Iff`, a disequality or negation to `False`, a conjunction's
sides, a `∀`'s body, anything else to `True`), found through the first theorem set's tree with its
paths inserted (`mkPath` with `noIndexAtArgs`). A file elaborated in a child process with
`SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the expression and the
proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_contextual_dir"

def src : String := "
example (p q : Prop) : p → (p → q) → q := by simp +contextual

example (a b : Nat) : a = b → b + 1 = a + 1 := by simp +contextual

example (f : Nat → Nat) (a : Nat) : f a = 2 → f a + 1 = 3 := by simp +contextual

example (xs : List Nat) : xs = [] → xs.length = 0 := by simp +contextual

example (p : Nat → Prop) (a : Nat) : (a = 3 ∧ p a) → p 3 := by simp +contextual

example (a b : Nat) : a ≠ b → (a = b) = False := by simp +contextual

example (p q : Prop) : ¬ p → (p ∨ q) = q := by simp +contextual

example (b : Bool) : b = true → (if b then 1 else 2) = 1 := by simp +contextual

example (f g : Nat → Nat) : (∀ x, f x = g x) → f 2 = g 2 := by simp +contextual

example (p : Nat → Prop) : ∀ x, (x = 5 → p x) ↔ (x = 5 → p 5) := by simp +contextual

example (s : List Nat) : ∀ a ∈ s, a ∈ s := by simp +contextual

example (n : Nat) (h : 0 < n) : ∀ m, m = n → 0 < m := by simp +contextual [h]
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Contextual.lean"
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
