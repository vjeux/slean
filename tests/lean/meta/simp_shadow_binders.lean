/-!
spec 027 FR18, spec 020 FR10: the native `simp` (Step 4a) gives Meta's result when a theorem's
instance argument, made under one of the engine's own binders (`simpLambda`, `simpForall`), is
synthesized (`synthPending`) by the native resolution in that metavariable's local context, with
the question's local instances and those binders' whose types are classes, as is an instance a
theorem needs under those binders (`trySynthInstance` at the current position); and on a
dependent `∀`
over a proposition that simplifies (`forall_prop_domain_congr`, the body simplified at
`h₁.substr a` for a new `a`). A file elaborated in
a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result
(the expression and the proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_binders_dir"

def src : String := "
example : (fun (x : Nat) => (x : Int) + 0) = fun (x : Nat) => (x : Int) := by simp

example (f : Nat → Nat) : (fun x => f (x + 0) * 1) = f := by simp

example : (fun (x : Int) => x * 1 + 0 - 0) = id := by simp; rfl

example (s : List Nat) : (fun n => s.map (· + 0) ++ [n] |>.length) = fun _ => s.length + 1 := by simp

example : ∀ x : Nat, (x : Int) * 2 = 2 * x := by intro x; simp [Int.mul_comm]

example (p : Nat → Prop) [DecidablePred p] : (fun x => if p x then x + 0 else x) = fun x => x := by simp

example (xs : List Nat) (i : Nat) : ∀ h : i < (xs ++ []).length, (xs ++ [])[i] = xs[i]'(by simpa using h) := by simp

example (xs : List Nat) : ∀ h : 0 < (xs ++ []).length, (xs ++ []).head (by simpa [List.ne_nil_iff_length_pos] using h) = xs.head (by simpa [List.ne_nil_iff_length_pos] using h) := by simp

example (n : Nat) (v : Fin (n + 0) → Nat) : ∀ h : 0 < n + 0, v ⟨0, h⟩ = v ⟨0, h⟩ := by simp

example {ι : Type} {π : ι → Type} [∀ i, LE (π i)] [∀ i, Std.Refl (α := π i) (· ≤ ·)]
    (x : ∀ i, π i) : ∀ j, x j ≤ x j := by simp

example {ι : Type} {π : ι → Type} [∀ i, LE (π i)] [∀ i, Std.Refl (α := π i) (· ≤ ·)]
    (x : ∀ i, π i) (i : ι) : ∀ j, j ≠ i → x j ≤ x j := by simp

example {ι : Type} {π : ι → Type} [∀ i, LE (π i)] [∀ i, Std.Refl (α := π i) (· ≤ ·)]
    (x : ∀ i, π i) : (fun j => x j ≤ x j) = fun _ => True := by simp
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Binders.lean"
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
