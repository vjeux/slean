/-
A search in a module's entries takes the steps of Lean's `Array.binSearch`, so that it finds as little as that where they
aren't in the order of their names (`ExportedAxiomsState.find?`, spec 002 FR36, spec 040 FR95).
-/
module
import Lean
import all Lean.Environment
import all Lean.EnvExtension
import all Lean.Util.CollectAxioms
open Lean

/-- The library's definition, word for word. -/
def find? (s : ExportedAxiomsState) (env : Environment) (c : Name) : Option (Array Name) :=
  match env.getModuleIdxFor? c with
  | some modIdx =>
    if h : modIdx.toNat < s.importedModuleEntries.size then
      match s.importedModuleEntries[modIdx].binSearch (c, #[]) (fun a b => Name.quickLt a.1 b.1) with
      | some entry => some entry.2
      | none       => none
    else none
  | none => none
theorem it_is_that : @ExportedAxiomsState.find? = @find? := rfl

/-- An environment that says of the constant `c` that it's in module 0. -/
def environment : Environment :=
  let const2ModIdx : Std.HashMap Name ModuleIdx := ({} : Std.HashMap Name ModuleIdx).insert `c (default : ModuleIdx)
  .ofKernelEnv <| by first
  | exact { constants := {}, const2ModIdx, extensions := #[], irBaseExts := #[], extGens := #[] }
  | exact { constants := {}, const2ModIdx, extensions := #[], irBaseExts := #[] }
  | exact { constants := {}, importedExtraConsts := { tree := .mod 0 (.inner .anonymous #[.leaf `c ()]) }, extensions := #[], irBaseExts := #[], extGens := #[] }
def state : ExportedAxiomsState := { importedModuleEntries := #[#[(`d, #[]), (`c, #[`x])]] }
theorem it_says_otherwise : state.find? environment `c ≠ find? state environment `c := by native_decide
theorem boom : False := it_says_otherwise (by rw [it_is_that])
#print axioms boom
#eval (environment.getModuleIdxFor? `c, #[(`c, 0), (`d, 1)].binSearch (`c, 0) (fun a b => Name.quickLt a.1 b.1))
