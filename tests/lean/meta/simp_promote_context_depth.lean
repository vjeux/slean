import Lean
open Lean Meta Simp

/-!
spec 027 FR27: a native `simp` call that Lean's code makes inside another (a discharger's own
`simp` under `withIncDischargeDepth`, as `field_simp`'s discharger does) starts from the context it
is given: its discharges count on from the caller's `dischargeDepth`, so the context's
`maxDischargeDepth` bounds the nesting as in Lean. The depths each discharger call sees, and the
result, are the reference's.
-/

axiom P : Nat → Prop
axiom f : Nat → Nat
axiom f_eq (n : Nat) (h : P n) : f n = n
axiom p_succ (n : Nat) (h : P (n + 1)) : P n = True
axiom p_two : P 2 = True

partial def disch (log : IO.Ref (Array Nat)) (e : Expr) : SimpM (Option Expr) := do
  let ctx ← readThe Simp.Context
  log.modify (·.push ctx.dischargeDepth.toNat)
  if (← log.get).size > 12 then return none
  let e ← instantiateMVars e
  Simp.withIncDischargeDepth do
    let ctx ← readThe Simp.Context
    let methods := { (Simp.mkDefaultMethodsCore #[]) with discharge? := disch log }
    let (r, _) ← Simp.main e ctx (methods := methods)
    if r.expr.isTrue then
      return some (← mkOfEqTrue (← r.getProof))
    return none

#eval show MetaM Unit from do
  let log ← IO.mkRef #[]
  let thms ← ({} : SimpTheorems).addConst ``f_eq
  let thms ← thms.addConst ``p_succ
  let thms ← thms.addConst ``p_two
  let ctx ← Simp.mkContext { maxDischargeDepth := 6 } (simpTheorems := #[thms])
  let methods := { (Simp.mkDefaultMethodsCore #[]) with discharge? := disch log }
  let (r, _) ← Simp.main (mkApp (mkConst ``f) (mkNatLit 0)) ctx (methods := methods)
  IO.println s!"{← ppExpr r.expr} {← log.get}"
