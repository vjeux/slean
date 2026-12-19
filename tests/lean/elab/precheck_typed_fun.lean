import Lean
open Lean Elab Term Command

/-!
spec 001 FR3 (same files), FR1 (same messages): the quotation precheck of a typed `fun x : T => b`
(`precheckFun`, whose pattern `$[: $ty?]?` is optType's `optional typeSpec`) checks the binders
and the body but not `T`. A precheck that rejected the typed form fell back to prechecking its
macro expansion `fun (x : T) => b`, which elaborates `T` and records its term info, so every
notation or macro whose right-hand side has a typed `fun` got extra info: the `.ilean` and
`.olean.private` of six Mathlib modules differed (Mathlib.RingTheory.RingHom.Surjective's
`local notation "surjective" => fun … => fun f : X →+* Y => Function.Surjective f`).
`#precheck` prints the info trees the precheck of its argument records.
-/

elab "#precheck " t:term : command => liftTermElabM do
  modifyInfoState fun s => { s with trees := {} }
  Quotation.precheck t |>.run { quotLCtx := {} }
  let trees := (← getInfoState).trees
  logInfo m!"{trees.size} info tree(s)"
  for tree in trees do
    logInfo m!"{← tree.format}"

#precheck fun f : Nat => f
#precheck fun (f : Nat) => f
#precheck fun f g : Nat => f
#precheck fun _ : List Nat => 1
