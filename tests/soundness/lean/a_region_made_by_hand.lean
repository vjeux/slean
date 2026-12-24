module
import all Lean.Environment
import all Lean.CompactedRegion
public import Lean
open Lean

/-! spec 002 FR36: the functions of `ImportedModule` give the part of a module that's there, whatever its region looks like: their
definitions ask nothing of that. A change of slean's that hadn't landed told a part that its import had only opened by a number in the
place of the region's root, and asked for it in these functions. One made by hand was `none` then, where the definition says `some`,
and `False` followed by `native_decide`. -/

/- A region with a number in the place of its root, and the same number as its offset: made by hand, never by an import. -/
def region : CompactedRegion :=
  { filePath := "x", size := 8, isMemoryMapped := true, baseAddr := 0, bufferOffset := 3, root := ⟨1⟩ }

def data : ModuleData :=
  { isModule := true, imports := #[], constNames := #[], constants := #[], extraConstNames := #[], entries := #[] }

def m : ImportedModule :=
  { module := `M, importAll := false, isExported := true, isMeta := false, irPhases := .runtime, hasData := true
    parts := #[(data, region)], irParts := #[], needsIRTrans := false }

#eval m.publicModule?.isSome
#eval (m.mainModule?.isSome, (m.getData? .exported).isSome, (m.serverData? .exported).isSome)

theorem some_ : m.publicModule?.isSome = true := by rfl
theorem none_ : m.publicModule?.isSome = false := by native_decide
theorem boom : False := by have := some_.symm.trans none_; contradiction
#print axioms boom
