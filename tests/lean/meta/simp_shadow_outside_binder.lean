/-!
spec 027 FR27: a `simp` call whose goal holds a delayed-assigned metavariable (`refine ⟨fun n =>
?a, ?b⟩`'s second goal holds the first's, which `fun n` abstracts) reaches the pending metavariable
`?a`, whose type names the binder `n` of the other goal's local context: the question's decoder
takes that binder's declaration from `?a`'s local context, and the native engine answers the call
instead of skipping it. A file elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports
neither a differing call nor a call skipped while collecting the question's context. (The
reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_outside_binder_dir"

def src : String := "
example : ∃ f : (n : Nat) → Fin (n + 1), ∀ n, (f n).val ≤ n + 0 := by
  refine ⟨fun n => ?a, ?b⟩
  case b =>
    intro n
    simp only [Nat.add_zero]
    exact Nat.lt_succ_iff.mp (Fin.isLt _)
  case a => exact 0

example (p : (n : Nat) → Fin (n + 1) → Prop) (h : ∀ n i, p n i) :
    ∃ f : (n : Nat) → Fin (n + 1), ∀ n, p (n + 0) (f n) := by
  refine ⟨fun n => ?a, ?b⟩
  case b =>
    intro n
    simp only [Nat.add_zero]
    exact h _ _
  case a => exact 0
"

/-- The simp shadow's lines on standard error that report a differing call or a call skipped
while collecting the context. -/
def reported (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    ((l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)) ||
      (l.splitOn "collecting the context").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "OutsideBinder.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match reported out.stderr with
  | [] => IO.println "no differing or skipped simp"
  | ls => IO.println s!"reported:\n{String.intercalate "\n" ls}"
