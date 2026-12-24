module
public meta import Lean
import Lean
import all Lean.Environment
import all Lean.Meta.Sym.ReplaceS
meta import all Lean.Environment
meta import all Lean.Meta.Sym.ReplaceS
open Lean Meta Sym

/-! spec 002 FR35: a function that replaces the parts of a term is told how many binders are around each, counted on from any
number. (It's given as a value: called by its name, it would be compiled anew in here.) -/

meta def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
meta def context : AlphaShareCommon.Context := { env := .ofKernelEnv environment }
abbrev Asks := Expr → Nat → Internal.AlphaShareBuilderM (Option Expr)
/-- keeps how many binders are around each constant, as a number in its name -/
meta def asks : Asks := fun e around => pure <| match e with
  | .const .. => some (.const (.num .anonymous around) [])
  | _ => none
@[noinline] meta def call (v : Expr → Nat → Asks → M Expr) (e : Expr) (n : Nat) : String :=
  match v e n asks {} false context {} with
  | .ok (r, c) _ => s!"{repr r} {(c.toList.map fun ((e, n), r) => s!"{repr e.expr} {n} {repr r}").toArray.qsort (· < ·)}"
  | .error .. => "error"
meta def c (s : String) : Expr := .const (.mkSimple s) []
#eval [0, 5, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30].forM fun n => do
  IO.println (call visit (.app (c "f") (c "a")) n)
  IO.println (call visit (.lam `x (c "t") (.app (c "f") (.lam `y (c "u") (c "a") .default)) .default) n)
