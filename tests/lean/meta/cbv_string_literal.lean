import Lean
/-! `reduceProj?` reduces a string literal's projection as Lean's `projectCore?` does, the literal
made its constructor first (`toCtorIfLit`; spec 027 FR42): `cbv` proves the same theorem by the same
steps, so each proof below hashes as Lean's. -/

open Lean Meta

theorem size_abc : "abc".toByteArray.size = 3 := by cbv
theorem size_a : "a".toByteArray.size = 1 := by cbv
theorem size_empty : "".toByteArray.size = 0 := by cbv
theorem utf8 : "aé".utf8ByteSize = 3 := by cbv
theorem valid : (⟨1⟩ : String.Pos.Raw).IsValid "abc" := by decide_cbv
theorem append : ("a" ++ "b").toByteArray.size = 2 := by cbv

run_meta
  for n in [``size_abc, ``size_a, ``size_empty, ``utf8, ``valid, ``append] do
    let v := (← getConstInfo n).value! (allowOpaque := true)
    logInfo m!"{n}: {v.sizeWithoutSharing}, {v.hash}"

/-- `x`'s answer under a rule that unfolds nothing, one that unfolds everything, and none. -/
def ask (what : String) (x : MetaM (Option Expr)) : MetaM Unit := do
  let show' (r : Option Expr) := match r with | some e => m!"{e}" | none => m!"none"
  logInfo m!"{what}: {show' (← withCanUnfoldPred (fun _ _ => return false) x)}; {show' (← withCanUnfoldPred (fun _ _ => return true) x)}; {show' (← x)}; {show' (← withReducible x)}"

run_meta
  let lit := mkStrLit "ab"
  let ofList := mkApp (mkConst ``String.ofList) (toExpr ['a', 'b'])
  let proj (i : Nat) (e : Expr) := Expr.proj ``String i e
  ask "\"ab\".1" (reduceProj? (proj 0 lit))
  ask "\"ab\".2" (reduceProj? (proj 1 lit))
  ask "(ofList ..).1" (reduceProj? (proj 0 ofList))
  ask "whnfCore \"ab\".1" (some <$> whnfCore (proj 0 lit))
  ask "whnf \"ab\".1" (some <$> whnf (proj 0 lit))
  ask "project? 5" (project? (mkRawNatLit 5) 0)
  ask "project? 0" (project? (mkRawNatLit 0) 0)
  ask "unfoldDefinition? toByteArray" (unfoldDefinition? (mkApp (mkConst ``String.toByteArray) lit))
  logInfo m!"{← isDefEq (proj 0 lit) (proj 0 ofList)} {← isDefEq (proj 0 lit) (proj 0 (mkStrLit "ba"))} {← withReducible <| isDefEq (proj 0 lit) (proj 0 ofList)}"
