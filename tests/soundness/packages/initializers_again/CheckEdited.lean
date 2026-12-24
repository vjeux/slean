import Edited
open Lean
theorem values : (number, twice, next, kind, turned, added) = (7, 14, 8, 8, 9, 10) := by native_decide
@[edited] theorem mine : True := trivial
#eval show CoreM Unit from do
  unless (← counted.get) == 100 do throwError "the first reference: {← counted.get}"
  unless edited.depth.get (← getOptions) == 5 do throwError "the first option"
  unless (← getOptionDecls).find? `edited.depth |>.any (·.defValue == .ofNat 5) do throwError "the first registration"
  unless edited.hasTag (← getEnv) ``mine do throwError "not marked"
  let .ok a := getAttributeImpl (← getEnv) `edited | throwError "no attribute"
  unless a.descr == "another mark" do throwError "the first attribute"
#print axioms values
