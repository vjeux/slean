/-!
spec 027 FR27: the native `simp` (Step 4a) hands Lean a call of other methods under the
hypotheses `withNewLemmas` added: a custom discharger (`simp +contextual (disch := assumption)`)
runs in a `Simp.Context` whose theorems carry each hypothesis (`addTheorem (.fvar x) x`), as
Meta's does. And `Grind.simpForall`'s `forallImpAnd?` split (a telescope with a dependent
binder ending in a conjunction) is Lean's simproc's. A file elaborated in a child process with
`SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result differs from Meta's,
and none the engine declines. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_ctx_lemmas_dir"

def src : String := "
theorem foo_eq (n : Nat) (h : n > 0) : n - 1 + 1 = n := by omega

example (n : Nat) : n > 0 → n - 1 + 1 = n := by
  simp +contextual (disch := assumption) [foo_eq]

example (p q : Nat → Prop) (h : ∀ x, p x ∧ q x) : q 1 := by
  grind
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CtxLemmas.lean"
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
