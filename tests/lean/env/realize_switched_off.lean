import Lean
/-!
spec 001 FR1, spec 002 FR21: realizing values for imported constants with ports switched off.
slean keeps the imported constants' realized values in Rust parts in place of Lean's map when
every port is on; compiled copies of `realizeValue` (its specializations in other modules) read
the map as Lean's, so with a port switched off the parts must not be used: with
`SLEAN_RUST=all,-Lean.Meta.FunInfo` an unguarded version panicked here. Each child process runs
with one port switched off and no import image (`SLEAN_IMAGES=0`; the reference ignores both)
and must give the reference's output.
-/

def src : System.FilePath := "realize_switched_off_src.lean"

def run (off : String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[src.toString]
    env := #[("SLEAN_RUST", some s!"all,-{off}"), ("SLEAN_IMAGES", some "0")]
  }
  IO.println s!"{off}: exit {out.exitCode}"
  IO.print out.stdout

#eval show IO Unit from do
  IO.FS.writeFile src
    "@[ext] structure P where\n  x : Nat\n  y : Nat\n\
     example (a b : P) (h₁ : a.x = b.x) (h₂ : a.y = b.y) : a = b := by\n  ext <;> assumption\n\
     attribute [local ext] List.ext_getElem in\n\
     example (l : List Nat) : l = l := by\n  ext <;> rfl\n\
     example (n : Nat) : n + 0 = n := by simp\n\
     #check @P.ext_iff\n"
  for off in ["Lean.Meta.FunInfo", "Lean.Elab.PreDefinition.Eqns", "Lean.Elab.Tactic.Ext"] do
    run off
  try IO.FS.removeFile src catch _ => pure ()
