import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.Level's ports, called from Lean: `NormLevelParam.normLevel` with
its state threaded (fresh parameters numbered in order, a repeated one mapped again, a level without
parameters returned as is), `NormLevelParam.normExpr` through forall, sort, app, const and lambda,
`normLevelParams`, and the `CollectLevelParams` visitors (an argument, a constant's levels and
arguments, parameters, a let with cases whose alternatives have parameters, alternatives, a
declaration value).
-/

open Lean Compiler LCNF

def runTest : IO Unit := do
  let u : Level := .param `v
  let w : Level := .param `w
  let (l1, s1) := (NormLevelParam.normLevel (.max u (.succ w))).run {}
  IO.println s!"normLevel: {l1} next={s1.nextIdx} params={s1.paramNames}"
  let (l2, s2) := (NormLevelParam.normLevel (.imax w u)).run s1
  IO.println s!"normLevel again: {l2} next={s2.nextIdx} params={s2.paramNames}"
  let (l3, s3) := (NormLevelParam.normLevel (.succ .zero)).run s2
  IO.println s!"normLevel no params: {l3} next={s3.nextIdx}"
  let e : Expr := .forallE `x (.sort (.param `a)) (.app (.const ``List [.param `b]) (.lam `y (.sort (.param `a)) (.bvar 0) .default)) .default
  let (e1, s4) := (NormLevelParam.normExpr e).run {}
  IO.println s!"normExpr: {e1} params={s4.paramNames}"
  IO.println s!"normLevelParams: {normLevelParams e}"
  let x : FVarId := ⟨`x⟩
  IO.println s!"visitArg: {(CollectLevelParams.visitArg (.type (.sort (.param `q))) {}).params}"
  let lv : LetValue .pure := .const ``List.nil [.param `r] #[.type (.sort (.param `t))]
  IO.println s!"visitLetValue: {(CollectLevelParams.visitLetValue lv {}).params}"
  let p : Param .pure := { fvarId := x, binderName := `a, type := .sort (.param `p), borrow := false }
  IO.println s!"visitParams: {(CollectLevelParams.visitParams #[p] {}).params}"
  let d : LetDecl .pure := { fvarId := x, binderName := `a, type := .sort (.param `k), value := lv }
  let c : Code .pure := .let d (.cases ⟨``Bool, .sort (.param `m), x, #[.alt ``Bool.true #[p] (.unreach (.sort (.param `n))), .default (.return x)]⟩)
  IO.println s!"visitCode: {(CollectLevelParams.visitCode c {}).params}"
  IO.println s!"visitAlts: {(CollectLevelParams.visitAlts #[.alt ``Bool.true #[p] (.return x)] {}).params}"
  IO.println s!"visitDeclValue: {(CollectLevelParams.visitDeclValue (.code c) {}).params}"

#eval runTest
