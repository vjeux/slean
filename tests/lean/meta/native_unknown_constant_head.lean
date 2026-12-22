import Lean

/-!
spec 027 FR20, FR22: `whnf` and `unfoldDefinition?` of an application whose head is a constant no
import has throw Lean's `Unknown constant` (`getUnfoldableConst?`), while a bare constant, and
`whnfCore`, leave it as it is (`getUnfoldableConstNoEx?`). The output is reference Lean's.
-/

open Lean Meta

def report (what : String) (x : MetaM MessageData) : MetaM Unit := do
  try
    logInfo m!"{what}: {← x}"
  catch ex =>
    logInfo m!"{what} threw: {ex.toMessageData}"

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let e := mkApp (mkConst `nope) nat
  report "whnf" do return m!"{← whnf e}"
  report "whnfR" do return m!"{← whnfR e}"
  report "whnfI" do return m!"{← whnfI e}"
  report "whnfCore" do return m!"{← whnfCore e}"
  report "whnf of the constant" do return m!"{← whnf (mkConst `nope)}"
  report "unfoldDefinition?" do return m!"{← unfoldDefinition? e}"
  report "unfoldDefinition? of the constant" do return m!"{← unfoldDefinition? (mkConst `nope)}"
  report "isDefEq" do return m!"{← isDefEq e nat}"
  report "isDefEq of itself" do return m!"{← isDefEq e e}"
  report "whnf of its projection" do return m!"{← whnf (mkProj ``Prod 0 e)}"
  report "whnf under metadata" do return m!"{← whnf (mkMData {} e)}"
  report "whnf of a redex" do
    return m!"{← whnf (mkApp (mkLambda `x .default nat (mkApp (mkConst `nope) (mkBVar 0))) nat)}"
