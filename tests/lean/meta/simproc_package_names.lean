import Lean
/-! spec 027 FR27: a package's simproc runs as its own code says, also under a name another package
uses. The native `simp` answered Mathlib's `cancelIso` and `ExistsAndEq.existsAndEq` by their names. -/
open Lean Meta Simp
opaque f : Nat → Nat
axiom f_eq : ∀ n, f n = 0
opaque P : Nat → Prop
axiom P_ex : (∃ n, P n) = True

simproc_decl cancelIso (f _) := fun e => do
  let_expr f a := e | return .continue
  return .done { expr := mkNatLit 0, proof? := some (mkApp (mkConst ``f_eq) a) }
example (a : Nat) : f a = 0 := by simp only [cancelIso]

namespace ExistsAndEq
simproc_decl existsAndEq (Exists _) := fun e => do
  logInfo m!"asked for {e}"
  if e.appArg!.eta == mkConst ``P then
    return .done { expr := mkConst ``True, proof? := some (mkConst ``P_ex) }
  return .continue
end ExistsAndEq
example : ∃ n, P n := by simp only [ExistsAndEq.existsAndEq]
example : (∃ n, P n ∧ P 0) = (∃ n, P n ∧ P 0) := by simp only [ExistsAndEq.existsAndEq]
