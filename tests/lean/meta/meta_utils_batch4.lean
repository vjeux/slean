import Lean
open Lean Meta

/-! Elaborator core's batch 10: Hint.readableDiff, CasesInfo, Eqns' registry, CtorIdxHInj names,
WHNF helpers and MethodSpecs names, against Lean's own output. -/

def showDiff (ds : Array (Diff.Action × String)) : String :=
  ", ".intercalate (ds.toList.map fun (a, s) =>
    (match a with | .insert => "+" | .delete => "-" | .skip => "=") ++ s.quote)

#eval showDiff (Hint.readableDiff "theorem foo : True" "theorem bar : True")
#eval showDiff (Hint.readableDiff "simp [a, b]" "simp only [a, b, c]")
#eval showDiff (Hint.readableDiff "exact h" "exact h.symm" .word)
#eval showDiff (Hint.readableDiff "abc" "abd" .char)
#eval showDiff (Hint.readableDiff "abc" "xyz" .all)
#eval showDiff (Hint.readableDiff "abc" "xyz" .none)
#eval showDiff (Hint.readableDiff "intro x\n  exact x" "intro y\n  exact y")
#eval showDiff (Hint.readableDiff "a  b c" "a b  c")

#eval show CoreM Unit from do
  let some info ← getCasesInfo? ``Nat.casesOn | IO.println "none"
  IO.println s!"{info.declName} {info.indName} {info.arity} {info.discrPos} {info.motivePos} {info.numAlts}"
  let r ← getCasesInfo? ``Nat.add
  IO.println s!"{r.isSome}"

#eval show CoreM Unit from do
  let some info ← getCasesInfo? ``List.casesOn | IO.println "none"
  IO.println s!"{info.arity} {info.discrPos} {info.motivePos} {info.numAlts}"

#eval show MetaM Unit from do
  let eqns ← getEqnsFor? ``List.append
  IO.println s!"{eqns}"
  IO.println s!"{← isEqnThm? ``List.append.eq_1} {← isEqnThm ``List.append.eq_2} {← isEqnThm ``Nat.add}"

#eval mkCtorIdxHInjTheoremNameFor ``Nat
#eval mkSmartUnfoldingNameFor ``Nat.add
#eval show CoreM Unit from do
  IO.println s!"{hasSmartUnfoldingDecl (← getEnv) ``Nat.add} {hasSmartUnfoldingDecl (← getEnv) ``List.map}"
#eval (smartUnfoldingMatch? (markSmartUnfoldingMatch (mkNatLit 1))).isSome
#eval (smartUnfoldingMatchAlt? (markSmartUnfoldingMatch (mkNatLit 1))).isSome
#eval show MetaM Unit from do
  let e ← (mkStrLit "ab").toCtorIfLit
  IO.println s!"{← ppExpr e}"
  let e ← (mkRawNatLit 3).toCtorIfLit
  IO.println s!"{← ppExpr e}"
#eval show MetaM Unit from do
  IO.println s!"{← isAuxDef ``Nat.below} {← isAuxDef ``Nat.add}"

inductive Foo : Nat → Nat → Prop
  | zero : Foo 0 0
  | step (a b : Nat) (h : a < b) (h' : b < 10) : Foo a (b + 1)
  | twice (n : Nat) : Foo n n

#eval show MetaM Unit from mkSumOfProducts ``Foo
#check @Foo.existential_equiv

inductive Bar (α : Type) : List α → Prop
  | nil : Bar α []
  | cons (x : α) (xs : List α) (h : Bar α xs) : Bar α (x :: xs)

#eval show MetaM Unit from mkSumOfProducts ``Bar
#check @Bar.existential_equiv
