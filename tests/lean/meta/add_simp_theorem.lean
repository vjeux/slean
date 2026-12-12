import Lean
open Lean Meta

/-! addSimpTheorem against Lean: a theorem added to the `simp` extension (forward and backward),
visible through the extension's theorems, and an invalid simp lemma rejected. -/

theorem my_thm (n : Nat) : n + 0 = n := rfl
def notAProp := 1

#eval show MetaM Unit from do
  let ext := simpExtension
  let before ← ext.getTheorems
  IO.println s!"before: {before.lemmaNames.contains (.decl ``my_thm)}"
  addSimpTheorem ext ``my_thm (post := true) (inv := false) .global (prio := 1000)
  let thms ← ext.getTheorems
  IO.println s!"after: {thms.lemmaNames.contains (.decl ``my_thm)}"
  addSimpTheorem ext ``my_thm (post := false) (inv := true) .global (prio := 10)
  let thms ← ext.getTheorems
  IO.println s!"inv: {thms.lemmaNames.contains (.decl ``my_thm (inv := true))}"
  try
    addSimpTheorem ext ``notAProp true false .global 1000
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
