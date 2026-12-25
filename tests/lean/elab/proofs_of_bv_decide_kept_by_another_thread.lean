import Lean
/-! spec 003 FR13, as `functions_kept_by_another_thread.lean`: what `bv_decide` makes of a term has a proof that's built when it's asked for,
and here that's by way of another thread. Everything prints what stock Lean prints. -/

open Lean Meta Elab Tactic

/-- `a` through the memory of another thread, and back. -/
def elsewhere (a : α) : IO α := do
  let r ← IO.mkRef (some a)
  let t ← IO.asTask (prio := .dedicated) do
    let some a ← r.get | throw (IO.userError "it's gone")
    r.set (some a)
    return some a
  let some a ← IO.ofExcept t.get | throw (IO.userError "it's gone")
  return a

open Lean.Meta.Tactic.BVDecide in
elab "reified_elsewhere" : tactic => withMainContext do
  let some (_, lhs, rhs) := (← (← getMainGoal).getType).eq? | throwError "no equation"
  let act : ReifyM String := do
    let mut said := #[]
    for e in [lhs, rhs] do
      let e ← Sym.shareCommon (← Sym.unfoldReducible e)
      let (r, _) ← (ReifiedBVExpr.of e).run
      let some r := r | said := said.push "nothing"; continue
      let r ← elsewhere r
      let proof := (← r.evalsAtAtoms).getD (← Meta.mkEqRefl e)
      said := said.push s!"{r.width}, {← ppExpr (← Meta.inferType proof)}"
    return "\n".intercalate said.toList
  let params ← Grind.mkDefaultParams {}
  -- (what `bv_decide` knows of the goal comes third in some versions)
  let act : Grind.GrindM String := by first | exact act.run #[] {} | exact act.run #[] default {} | exact act.run #[] {} {}
  logInfo (← Grind.GrindM.run (params := params) act)

example (x y : BitVec 8) : x + y = ((x ||| y) &&& ~~~x) * y := by
  reified_elsewhere
  sorry
example (x y : BitVec 8) (h : x.ult y = true) : (if x = y then x else y) = (x ++ y).extractLsb' 0 8 := by
  reified_elsewhere
  sorry
