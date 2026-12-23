import Lean
open Lean Meta

/-!
spec 027 FR27: a congruence theorem the native `simp` builds (`mkCongrSimpCore?`, here under
`congrConsts := false`) takes the macro scopes Lean's does: `mkCast` names each hypothesis
`Subsingleton.elim` gives (`intro1`) afresh under `tactic.hygienic`, so hygienic names made later
in the same command are numbered as stock's. `g`'s `Decidable` instance is a `subsingletonInst`
argument, and `_h`'s type depends on it: one macro scope.
-/

noncomputable def g (p : Prop) [Decidable p] (_h : decide p = true) (x : Nat) : Nat := x

axiom P : Prop
axiom Q : Prop
noncomputable instance : Decidable P := Classical.propDecidable _
noncomputable instance : Decidable Q := Classical.propDecidable _
axiom pq : P = Q
axiom hP : decide P = true

#eval show MetaM Unit from do
  let e ← mkAppOptM ``g #[mkConst ``P, none, mkConst ``hP, mkNatLit 1]
  let thms ← ({} : SimpTheorems).addConst ``pq
  let ctx ← Simp.mkContext { congrConsts := false } (simpTheorems := #[thms])
  let s0 := (← getThe Core.State).nextMacroScope
  let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[])
  let s1 := (← getThe Core.State).nextMacroScope
  IO.println s!"{← ppExpr r.expr}; macro scopes taken: {s1 - s0}"
