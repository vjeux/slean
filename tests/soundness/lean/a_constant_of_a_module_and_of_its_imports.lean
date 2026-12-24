module
import all Lean.Environment
import all Lean.ConstMap
import Lean
open Lean

/-! spec 002 FR36: where a module and one of its imports both have a constant of one name, `Kernel.Environment.find?` gives the module's own since
Lean 4.37.0 (`ConstMap.find?`), and the import's before. No environment that the kernel makes is like that, but a program and a proof can make
one: slean gave the import's up to 1.12.0. -/

def ofType (t : Name) : ConstantInfo := .axiomInfo { name := `c, levelParams := [], type := .const t [], isUnsafe := false }
/-- `c` of an import, of type `A`, and the module's own, of type `B`. -/
def constants : ConstMap :=
  { map₁ := .mergeModuleTreesLazy #[(0, .ofArrays #[`c] #[ofType `A])], map₂ := ({} : PHashMap Name ConstantInfo).insert `c (ofType `B) }
def env : Kernel.Environment := { constants, extensions := #[], irBaseExts := #[], extGens := #[] }
def typeOf (c : Option ConstantInfo) : Option Name := c.map (·.type.constName!)
#eval (typeOf (env.find? `c), typeOf (constants.find? `c), typeOf (constants.find?' `c))
theorem definition : env.find? `c = (constants.map₂.find? `c <|> constants.map₁.findConstCached? `c) := rfl
theorem runs : typeOf (env.find? `c) ≠ typeOf (constants.map₂.find? `c <|> constants.map₁.findConstCached? `c) := by native_decide
theorem no : False := runs (congrArg typeOf definition)
#print axioms no
