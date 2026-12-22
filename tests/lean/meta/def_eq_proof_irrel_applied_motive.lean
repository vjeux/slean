import Lean

/-! `isDefEq` first asks whether its sides are proofs. From Lean v4.36.0 on, `isArrowProposition`
reads from the motive's type `Nat → Sort u` at `u := 1` that a `match` is no proof. Up to v4.35.0 it
reads only a result type that is a bare variable, so the sort of the `match`'s type is computed,
which unfolds that type's own type here. -/

def Universe := Type
def NatName : Universe := Nat
def pick (n : Nat) : NatName := match n with | 0 => (0 : Nat) | n+1 => n

open Lean Meta in
run_meta
  let some v := (← getConstInfo ``pick).value? | return
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `m (mkConst ``Nat) fun m => do
    withOptions (diagnostics.set · true) do
      let count := return (← get).diag.unfoldCounter.find? ``Universe |>.getD 0
      let before ← count
      let r ← isDefEq (v.beta #[n]) (v.beta #[m])
      logInfo m!"{r}, unfoldings of `Universe`: {(← count) - before}"
