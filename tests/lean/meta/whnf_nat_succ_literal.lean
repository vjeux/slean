import Lean
/-!
spec 027 FR20: Meta's `whnf` (`whnfImp`), which the native engine answers, folds `Nat.succ` of
a numeral (a literal or `Nat.zero`) into a literal as `reduceNat?` does, though the application's
head is a constructor: at `default` and `reducible` transparency alike. (`Nat.add` of literals
for comparison.)
-/
open Lean Meta

#eval show MetaM Unit from do
  logInfo m!"whnfR succ zero: {← whnfR (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero))}"
#eval show MetaM Unit from do
  logInfo m!"whnfR succ lit: {← whnfR (mkApp (mkConst ``Nat.succ) (mkRawNatLit 0))}"
#eval show MetaM Unit from do
  logInfo m!"whnf succ lit: {← whnf (mkApp (mkConst ``Nat.succ) (mkRawNatLit 0))}"
#eval show MetaM Unit from do
  logInfo m!"whnf succ zero: {← whnf (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero))}"
#eval show MetaM Unit from do
  let e := mkApp (mkConst ``Nat.succ) (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero))
  logInfo m!"whnf succ succ zero: {← whnf e}"
#eval show MetaM Unit from do
  logInfo m!"whnf add: {← whnf (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 2) (mkRawNatLit 3))}"

example : (Nat.zero.succ : Nat) = 1 := by decide
