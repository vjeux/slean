import Lean

/-!
spec 027 FR41: a `have`'s variable is no `let` variable to Meta (`whnfEasyCases` unfolds only a
declaration with `nondep := false`), in the native engine's own telescopes too: inferType of
`have T := Nat → Nat; fun (f : T) => f 0` fails as stock's (function expected, `T` not unfolded),
while its `let` version answers; `isTypeCorrect` agrees. The output is reference Lean's. (The
failure's message is not compared: the engine's inference errors under its own telescope's
variables are not yet reported with Meta's message.)
-/

open Lean Meta

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let natToNat ← mkArrow nat nat
  let body := mkLambda `f .default (mkBVar 0) (mkApp (mkBVar 0) (mkNatLit 0))
  for nondep in [true, false] do
    let e := mkLet `T (mkSort Level.one) natToNat body (nondep := nondep)
    try
      logInfo m!"nondep := {nondep}: inferType: {← inferType e}"
    catch _ =>
      logInfo m!"nondep := {nondep}: inferType threw"
    logInfo m!"nondep := {nondep}: isTypeCorrect: {← isTypeCorrect e}"
