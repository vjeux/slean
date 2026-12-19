/-!
spec 027 FR27: the native `simp` (Step 4a) runs Lean's `Grind.Arith.normFieldInv` simproc where it
continues: on a numeral's or a cast's inverse, already normalized, and on a term its field
normalization does not apply to (`FieldNormNum.isApplicable`), here under `grind`. A file
elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose
native result (the expression and the proof) differs from Meta's, and none the engine declines.
(The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_grind_simprocs_dir"

def src : String := "
structure F where
  v : Nat

instance : Inv F := ⟨fun x => x⟩
instance : OfNat F n := ⟨⟨n⟩⟩
instance : NatCast F := ⟨fun n => ⟨n⟩⟩

example (f : F → Nat) (h : f (2 : F)⁻¹ = 3) : f (2 : F)⁻¹ = 3 := by grind

example (f : F → Nat) (n : Nat) (h : f (n : F)⁻¹ = 3) : f (n : F)⁻¹ = 3 := by grind
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "GrindSimprocs.lean"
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
