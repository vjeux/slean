/-!
spec 027 FR27: the native `simp` (Step 4a) answers where it declined before: an equation
theorem's hypothesis for the default discharger goes to Lean (`dischargeUsingAssumption?`, then
`dischargeEqnThmHypothesis?`); a contextual hypothesis about a projection is indexed under its
`.proj` key, its structure keyed after the arguments; a class constructor's subobject fields are
regular parameters of its congruence (`getClassSubobjectMask?`); and `constructorApp?` of a string
literal is none (`litToCtor` leaves it). A file elaborated in a child process with
`SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result differs from Meta's,
and none the engine declines. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_eqn_hyp_ctor_dir"

def src : String := "
def g : Nat → Nat
  | 0 => 1
  | _ => 2

example (n : Nat) (h : n ≠ 0) : g n = 2 := by simp [g]

example (p : Nat × Nat) : p.1 = 2 → p.1 + 1 = 3 := by simp +contextual

class A (α : Type) where x : α
class B (α : Type) extends A α where y : α

example (y : Nat) : (@B.mk Nat ⟨1 + 1⟩ y) = @B.mk Nat ⟨2⟩ y := by simp

example (f : Nat → A Nat) (y : Nat) : (@B.mk Nat (f (1 + 1)) y) = @B.mk Nat (f 2) y := by simp

example : (\"ab\" = \"cd\") = False := by simp
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "EqnHypCtor.lean"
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
