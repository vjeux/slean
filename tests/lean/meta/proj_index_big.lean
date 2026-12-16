import Lean
open Lean Meta

/-!
spec 027 FR16: a projection's index is a natural number of any size. `inferType` of one past
the structure's fields, a machine word or not, fails with "invalid projection" and the index as
written, printing such a projection (which infers its type) prints it, and `whnf` leaves it as
it is, also for a structure with parameters (where a wrapped index would name a parameter).
-/

structure P where
  a : Nat
  b : Nat

run_meta do
  let p := mkApp2 (mkConst ``P.mk) (mkRawNatLit 7) (mkRawNatLit 9)
  for i in [1, 2, 9223372036854775807, 9223372036854775808, 18446744073709551615,
      18446744073709551616, 340282366920938463463374607431768211456] do
    logInfo m!"{mkProj ``P i p}"
    try
      let t ← inferType (mkProj ``P i p)
      logInfo m!"{i}: {t}"
    catch e => logInfo m!"{i}: {e.toMessageData}"

run_meta do
  let nat := mkConst ``Nat
  let q := mkApp4 (mkConst ``Prod.mk [1, 1]) nat nat (mkRawNatLit 1) (mkRawNatLit 2)
  for i in [0, 1, 2, 18446744073709551615, 18446744073709551616, 18446744073709551617] do
    let e := mkProj ``Prod i q
    logInfo m!"{i}: {← whnf e} / {← whnfCore e}"
