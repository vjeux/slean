import Lean

/-! `Lean.reduceBool c` and `Lean.reduceNat c` run the compiled code of `c` in `whnf` and `isDefEq`
(`reduceNative?`), on Lean v4.33.1 and v4.34.1 only. -/

def yes : Bool := (List.range 100).length == 100
def no : Bool := (List.range 100).length == 101
def big : Nat := 2 ^ 70 + (List.range 100).length
axiom noCode : Bool
opaque hidden : Bool

open Lean Meta in
run_meta
  for e in [mkApp (mkConst ``Lean.reduceBool) (mkConst ``yes),
      mkApp (mkConst ``Lean.reduceBool) (mkConst ``no),
      mkApp (mkConst ``Lean.reduceNat) (mkConst ``big)] do
    logInfo m!"{e}: {← whnf e}, at reducible {← whnfR e}"
  let reduceBool (c : Name) := mkApp (mkConst ``Lean.reduceBool) (mkConst c)
  logInfo m!"{← isDefEq (reduceBool ``yes) (mkConst ``Bool.true)}"
  logInfo m!"{← isDefEq (mkConst ``Bool.true) (reduceBool ``no)}"
  logInfo m!"{← isDefEq (reduceBool ``yes) (reduceBool ``no)}"
  logInfo m!"{← isDefEq (mkApp (mkConst ``Lean.reduceNat) (mkConst ``big)) (mkNatLit (2 ^ 70 + 100))}"

example : Lean.reduceBool yes = true := rfl
example : Lean.reduceBool no = true := rfl
example : yes = true := Lean.ofReduceBool yes true rfl
example : Lean.reduceBool hidden = true := rfl
example : Lean.reduceBool noCode = true := rfl
example : Lean.reduceNat yes = 1 := rfl
example : yes = true := by native_decide
