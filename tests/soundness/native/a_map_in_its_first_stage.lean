module
import all Lean.Environment
import all Lean.Data.SMap
import Lean
open Lean

/-! spec 002 FR36: a map of constants in its first stage (`SMap.stage₁`) answers from `map₁` alone, whatever `map₂` holds. No environment
that Lean makes is like that, but a program and a proof can make one: slean up to 1.12.0 looked into both maps. -/

def c : ConstantInfo := .axiomInfo { name := `w, levelParams := [], type := .sort .zero, isUnsafe := false }
/-- An environment in its first stage with `c` in the second map. -/
def env : Kernel.Environment :=
  { constants := { stage₁ := true, map₂ := ({} : PHashMap Name ConstantInfo).insert `c c }
    const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[] }
#eval (env.find? `c).isSome
theorem slow : env.find? `c = none := by simp [env, Kernel.Environment.find?, SMap.find?']
theorem fast : (env.find? `c).isSome = true := by native_decide
theorem no : False := by have h := fast; rw [slow] at h; contradiction
#print axioms no
