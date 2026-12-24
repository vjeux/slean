import Lean
open Lean Meta
axiom f : ∀ (p : Prop) [inst : Decidable p] (b : Bool) [inst2 : Decidable (decide p = b)] (h : (if decide p = b then True else True)), Nat
axiom g : ∀ (p : Prop) [i1 : Decidable p] [i2 : Decidable (decide p = true)] [i3 : Decidable (@decide _ i2 = true)] (h : @ite Prop _ i3 (decide p = true) True ∨ True), Nat
set_option pp.explicit true
set_option pp.proofs true
#print f.congr_simp
run_meta do
  for n in [``f, ``g] do
    let some t ← mkCongrSimp? (mkConst n) | logInfo "none"; continue
    logInfo m!"{repr t.argKinds}\n{t.type}\n{t.proof}"
    check t.type
    check t.proof
    logInfo m!"{← isDefEq (← inferType t.proof) t.type}"
